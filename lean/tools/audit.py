"""Check that the supplied source tree, root statement and recorded evidence agree.
This performs file and receipt checks. For proof checking use Lean as in README.md.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parents[1]
name = "replay-8491d75a4ac9"
if len(sys.argv) > 1:
    name = sys.argv[1]
dest = base / "receipts" / name
cfg = json.loads((dest / "config.json").read_text())
report = (dest / "report.log").read_text()

def require(cond, msg):
    if not cond:
        raise SystemExit("Failed check: " + msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

require(cfg["roots"] == ["Porc.lean","Porc/Approximation.lean"] and cfg["name"] == name, "root or run identity")
require(sha(base / "tools/run_remote.py") == cfg["driver_sha256"], "source build driver")
require((base / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0-rc1", "Lean toolchain")
require("Lean (version 4.36.0-rc1," in report and "c9afcddf514a6772bd4d649f7cfc04eff0b9f15e" in report, "compiler version")
require(cfg["dependencies"]["mathlib"] == "2cabef97b63d3275776b8b060d802de6a6fa1055", "mathlib revision")
manifest = json.loads((base / "lake-manifest.json").read_text())
require({p["name"]:p["rev"] for p in manifest["packages"]} == cfg["dependencies"], "dependency pins")
for package, rev in cfg["dependencies"].items():
    require(f"dependency {package} {rev} tracked tree clean" in report, package)

visited = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
def visit(path):
    if path in visited:
        return
    visited.add(path)
    f = base / path
    digest, deps = cfg["files"][path]
    require(sha(f) == digest, path + " local source")
    require(report.count(f" VERIFIED {path} {digest} ") == 1, path + " build record")
    mods = re.findall(r"^(?:public )?import ((?:CebotarevDensity|Porc|Paper)\.[a-zA-Z0-9._]+|Porc$)", f.read_text(), re.M)
    require([m.replace(".", "/") + ".lean" for m in mods] == deps, path + " dependency edges")
    for dep in deps:
        visit(dep)
visit("Porc.lean")
visit("Porc/Approximation.lean")
require(visited == set(cfg["files"]), "closed local graph")
sources = {str(p.relative_to(base)) for d in ["Porc","Paper","CebotarevDensity"] for p in (base / d).rglob("*.lean")}
require(visited == sources | {"Porc.lean"}, "unaccounted source file")
require(len(visited) == 181 and report.count(" VERIFIED ") == 181, "number of compiled modules")
slots = re.findall(r" CPUs (\d+),(\d+) \d+ audits", report)
require(len(slots) == len(visited) and all(0 <= int(i) < int(j) <= 31 for i,j in slots), "recorded CPU pairs")
target = (base / "notes/target.txt").read_text()
statement = (base / "Porc/Statement.lean").read_text()
require(statement.startswith(target[:target.index("theorem main")]), "original counting definitions")
positive = target.split("theorem main : ",1)[1].split(" := by",1)[0]
require("theorem not_main : ¬ (" + positive + ") :=" in (base / "Porc.lean").read_text(), "literal target negation")
require(report.endswith("ALL VERIFIED\n") and " FAILED " not in report, "clean build")
require("sorryAx" not in report, "no placeholder axiom")
audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
for theorem, flags in audits:
    require({x.strip() for x in flags.split(",") if x.strip()} <= allowed, theorem)
new = ("Porc.Approx.theorem25", "Porc.Approx.mem_errors_iff", "Porc.Approx.leading_term",
       "Porc.Approx.leading_comparison")
for t in new + ("Porc.Approx.error_profile", "Porc.Approx.first_layer", "Porc.eventual_failure", "Porc.finitely_many_PORC", "Porc.disproof",
          "OMA.S_higman_porc_conjecture.not_main", "Porc.excluded_tail",
          "Porc.single_count", "Porc.simultaneous_count", "Porc.Measurement.not_admissible"):
    require(any(t == a for a,_ in audits), "missing audit for " + t)
print("Matching build receipts for", len(visited), "Lean files and", len(audits), "axiom reports")
print("Counting definitions and direct negation match notes/target.txt")
require(sha(base / "tools/export_audit.py") == "9ed4f404beca349f943eeb3f0199e5ef0c9c7f6552ccbc7be1d196a689015876", "export audit script")
kernel = dest / "kernel.log"
require(kernel.is_file(), "kernel receipt missing")
if kernel.exists():
    log = kernel.read_text()
    require("driver SHA256 " + sha(base / "tools/kernel_remote.py") in log, "kernel driver")
    hashes = json.loads((dest / "transcripts.json").read_text())
    for file in ("report.log", "kernel.log"):
        require(sha(dest / file) == hashes[file]["distributed"], "distributed copy of " + file)
    require("source build report SHA256 " + hashes["report.log"]["original"] in log, "recorded original build digest")
    require(log.rstrip().endswith("KERNEL REPLAY VERIFIED"), "kernel replay")
    print("Transcript hashes and original build digest reference verified")
    export = (dest / "export.log").read_text()
    check_hash = re.search(r"export SHA256 ([0-9a-f]{64})",export)
    require(check_hash is not None and "export bytes 993886523 SHA256 " + check_hash.group(1) in log, "export / kernel digest")
    require(export.rstrip().endswith("EXPORT AUDIT VERIFIED"), "export audit")
    require(set(re.findall(r"^axiom (.+)$",export,re.M)) == allowed, "exported axioms")
    require(set(re.findall(r"^theorem (\S+) type",export,re.M)) == {
        "Porc.eventual_failure", "Porc.finitely_many_PORC", "Porc.disproof",
        "OMA.S_higman_porc_conjecture.not_main", *new}, "exported theorem records")
    print("Export audit matches the kernel receipt")
require("Lean default kernel accepts the solution" in log, "kernel result")
require(sha(base / "lakefile.toml") in (dest/"lake-config.log").read_text(), "Lake configuration")
print("Theorem 25, first-layer argument, leading term and comparison accounted for")
