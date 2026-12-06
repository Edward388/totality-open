"""For every Contrib/<Id>_*.lean with `theorem <Id>_proof`, build it, check
`example : Open.<File>.<Id> := <Id>_proof` and that `#print axioms <Id>_proof` reports no axioms.
Usage: python3 ci/check_axioms.py [dir]   (default Contrib). Standard library only."""
import pathlib, re, subprocess, sys
IDS = {"O0": "PNP.O0", "O0eq": "PNP.O0eq", "O7": "PNP.O7", "Example": "PNP.Example", "G758": "Hodge.G758", "G510b": "Hodge.G510b", "G479c": "Hodge.G479c", "G795": "NS.G795", "G795cn": "NS.G795cn", "T39a": "BSD.T39a", "T39b": "BSD.T39b", "T39": "BSD.T39", "T45": "YangMills.T45", "HodgeConj": "HodgeF.HodgeConj", "NSFull": "NS.NSFull", "T39fullOrd": "BSDF.T39fullOrd", "T39full": "BSDF.T39full", "G479cQ": "Hodge.G479cQ", "T21": "Langlands.T21", "G4b2": "Langlands.G4b2"}
src = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "Contrib")
bad, found = 0, 0
for f in sorted(src.glob("*.lean")):
    mod = ".".join(f.with_suffix("").parts)
    b = subprocess.run(["lake", "build", mod], capture_output=True, text=True)
    if b.returncode != 0:
        print(b.stdout + b.stderr); print(f"FAIL build {f}"); bad = 1; continue
    for m in re.finditer(r"theorem\s+(\w+)_proof\b", f.read_text()):
        i = m.group(1)
        if i not in IDS: continue
        found += 1
        t = pathlib.Path("ci/_t.lean")
        t.write_text(f"import {mod}\nexample : Open.{IDS[i]} := {i}_proof\n#print axioms {i}_proof\n")
        r = subprocess.run(["lake", "env", "lean", str(t)], capture_output=True, text=True)
        out = r.stdout + r.stderr
        print(out)
        if r.returncode != 0 or "does not depend on any axioms" not in out or "error" in out:
            print(f"FAIL {i} in {f}"); bad = 1
        else:
            print(f"PASS {i} in {f}")
if found == 0 and src.name == "Contrib":
    print("no <Id>_proof theorem for a listed Id"); bad = 1
sys.exit(bad)
