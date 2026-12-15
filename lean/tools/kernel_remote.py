"""Jones only. Run by tools/kernel.py in the matching clean build."""
from pathlib import Path
import os,shutil,hashlib,subprocess as sp,time,datetime,re

def stamp(*args):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds'),*args,flush=True)

def sha(path):
    return sp.check_output(['sha256sum',str(path)]).decode().split()[0]

def run():
    stamp(os.uname().nodename,Path.cwd().name,os.sched_getaffinity(0))
    assert os.sched_getaffinity(0)<=set(range(8))
    stamp('driver SHA256',sha(__file__))
    stamp('waiting for successful clean source build')
    while not Path('done').is_file():
        time.sleep(5)
    report=Path('report.log').read_text()
    assert report.rstrip().endswith('ALL VERIFIED')
    os.environ['LEAN_PATH']=re.search('^LEAN_PATH (.+)$',report,re.M).group(1)
    for bin,h in [('leanexport','8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5'),
                  ('leanchecker','2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798')]:
        assert sha(shutil.which(bin))==h
        stamp(bin,h)
    for mod,h in re.findall(r'VERIFIED (.+?\.lean) [a-f0-9]{64} ([a-f0-9]{64}) CPUs',report):
        assert sha(Path('lib',mod).with_suffix('.olean'))==h,mod
    stamp('source build report SHA256',sha('report.log'))
    targets=['Porc.eventual_failure','Porc.finitely_many_PORC','Porc.disproof',
             'OMA.S_higman_porc_conjecture.not_main', 'Porc.Approx.mem_errors_iff',
             'Porc.Approx.theorem25', 'Porc.Approx.leading_term', 'Porc.Approx.leading_comparison']
    arg=['leanexport','Porc.Approximation','--',*targets]
    stamp(*arg)
    path=Path('Porc.jsonl')
    with path.open('xb') as out:
        sp.run(arg,check=True,stdout=out)
    stamp('export bytes',path.stat().st_size,'SHA256',sha(path))
    with path.open('rb') as f:
        stamp('export metadata',f.readline().decode().strip())
    arg=['leanchecker','--from-export',str(path)]
    stamp(*arg)
    sp.run(arg,check=True)
    stamp('KERNEL REPLAY VERIFIED')
try:
    run()
finally:
    Path('kernel.done').touch()
