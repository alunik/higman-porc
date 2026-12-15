"""Executed in a new Jones directory by replay.py with config prepended."""
import os,sys,shutil,hashlib,concurrent.futures as cf,re,subprocess as sp,queue,datetime
from pathlib import Path
def digest(bs):return hashlib.sha256(bs).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def echo(*args):print(*args,flush=True)
def run():
 files=config['files']
 assert Path.cwd().name==config['name']
 echo(now(),os.uname().nodename,os.sched_getaffinity(0))
 echo(sp.check_output(['lean','--version']).decode().strip())
 echo('mathlib',sp.check_output(['git','-C',os.environ['MATHSRC'],'rev-parse','HEAD']).decode().strip())
 assert os.sched_getaffinity(0) <= set(range(32))
 assert 'c9afcddf514a6772bd4d649f7cfc04eff0b9f15e' in sp.check_output(['lean','--version']).decode()
 tool=digest(Path(shutil.which('lean')).read_bytes())
 echo('lean SHA256',tool)
 assert tool=='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
 # Only the new object directory and individually pinned dependency packages.
 libs=[str(Path('lib').absolute())]
 for pkg,rev in sorted(config['dependencies'].items()):
  root=Path(os.environ['cache'],'packages',pkg)
  git=['git','-C',str(root),'--no-optional-locks']
  head=sp.check_output(git+['rev-parse','HEAD']).decode().strip()
  assert rev==head,(pkg,head,rev)
  assert not sp.check_output(git+['status','--porcelain','-uno']),pkg
  lib=root/'.lake/build/lib/lean'
  if lib.is_dir():libs.append(str(lib))
  echo('dependency',pkg,rev,'tracked tree clean')
 os.environ['LEAN_PATH']=':'.join(libs)
 echo('LEAN_PATH',os.environ['LEAN_PATH'])
 Path('logs').mkdir()
 for p,(sha,ds) in files.items():
  bs=Path('..',p).read_bytes()
  if digest(bs)!=sha:raise ValueError('Source mismatch: '+p)
  Path(p).parent.mkdir(parents=True,exist_ok=True)
  Path(p).write_bytes(bs)
  Path('lib',p).parent.mkdir(parents=True,exist_ok=True)
 echo(now(),'copied',len(files),'sources after hash verification')
 cores=queue.Queue()
 for i in range(12,16):cores.put(f'{2*i},{2*i+1}')
 def check(p):
  slot=cores.get()
  try:
   target=Path('lib',p).with_suffix('.olean')
   options=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3'] if p.startswith('CebotarevDensity/') else []
   cmd=['timeout','-k','10','900','taskset','-c',slot,'lean','-j2']+options+['-o',str(target),p]
   r=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT)
   Path('logs',p.replace('/','_')+'.log').write_bytes(r.stdout)
   out=r.stdout.decode(errors='replace')
   audits=re.findall(r"'[^']+' depends on axioms:\s*\[[^\]]*\]",out)
   forbidden=[name.strip() for a in audits for name in a.split('[')[-1].strip(']').split(',')
              if name.strip() not in {'propext','Quot.sound','Classical.choice',''}]
   if p == 'Porc.lean':
    echo(out)
    for name in ('Porc.single_count','Porc.simultaneous_count','Porc.Measurement.not_admissible',
                 'Porc.excluded_tail','Porc.eventual_failure','Porc.finitely_many_PORC',
                 'Porc.disproof','OMA.S_higman_porc_conjecture.not_main'):
     if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audits:
      forbidden.append('missing final audit for '+name)
   if p == 'Porc/Approximation.lean':
    for name in ('mem_errors_iff','theorem25','leading_term','leading_comparison'):
     if f"'Porc.Approx.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audits:
      forbidden.append('missing approximation audit for '+name)
   if r.returncode or forbidden or 'sorryAx' in out or "declaration uses 'sorry'" in out:
    echo(now(),'FAILED',p,forbidden,out[-2500:]);return False
   echo(now(),'VERIFIED',p,files[p][0],digest(target.read_bytes()),'CPUs',slot,len(audits),'audits')
   if audits and p!='Porc.lean':echo('\n'.join(audits))
   return True
  finally:cores.put(slot)
 done=set()
 todo=set(files)
 with cf.ThreadPoolExecutor(12) as pool:
  released=False
  live={}
  while todo or live:
   if not released and (not Path('../replay-cd3aa8c4076a').exists() or Path('../replay-cd3aa8c4076a/done').exists()):
    for i in range(8):cores.put(f'{2*i},{2*i+1}')
    released=True
    echo(now(),'Previous compiler pool finished, enabled CPU pairs 0-15 in addition to 24-31')
   for p in sorted(todo):
    if done.issuperset(files[p][1]):
     todo.remove(p);live[pool.submit(check,p)]=p
   if not live:break
   for fut in cf.wait(live,return_when=cf.FIRST_COMPLETED).done:
    p=live.pop(fut)
    if fut.result():done.add(p)
 echo(now(),len(done),'of',len(files),'failed or blocked',sorted(set(files)-done))
 if len(done)==len(files):echo('ALL VERIFIED')
try:run()
finally:Path('done').touch()
