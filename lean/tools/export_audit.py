"""Check theorem records and the axiom list in a Lean 4 export without loading terms."""
from pathlib import Path
import hashlib
import json
import sys

def require(b, msg):
    if not b:
        raise ValueError(msg)

def inspect(path):
    expected = {"Porc.eventual_failure", "Porc.finitely_many_PORC", "Porc.disproof",
                "OMA.S_higman_porc_conjecture.not_main", "Porc.Approx.mem_errors_iff",
                "Porc.Approx.theorem25","Porc.Approx.leading_term","Porc.Approx.leading_comparison"}
    required = {"propext","Classical.choice","Quot.sound"}
    names = {0:""}
    axioms, targets = set(),set()
    num = 0
    digest = hashlib.sha256()
    with path.open("rb") as src:
        for line in src:
            digest.update(line)
            if line.startswith(b'{"in":'):
                r = json.loads(line)
                if "num" in r:
                    prefix, label = r["num"]["pre"], str(r["num"]["i"])
                else:
                    prefix, label = r["str"]["pre"], r["str"]["str"]
                require(r["in"] not in names, "duplicate name ID")
                names[r["in"]] = names[prefix] + ("." if prefix else "") + label
            elif line.startswith(b'{"axiom":'):
                r = json.loads(line)["axiom"]
                name = names[r["name"]]
                require(name in required and not r["isUnsafe"], "unexpected axiom " + name)
                axioms.add(name)
                print("axiom", name)
            elif line.startswith(b'{"thm":'):
                num += 1
                r = json.loads(line)["thm"]
                name = names[r["name"]]
                if name in expected:
                    require(isinstance(r["value"],int), "missing theorem value")
                    print("theorem",name, "type",r["type"],"term",r["value"])
                    targets.add(name)
    print("theorem records",num)
    print("export SHA256",digest.hexdigest())
    require(axioms==required and targets==expected, (axioms,targets))
    print("EXPORT AUDIT VERIFIED")

if __name__=="__main__":
    inspect(Path(sys.argv[1]))
