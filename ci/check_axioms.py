"""For every Contrib/<Id>_*.lean with `theorem <Id>_proof`, build it, check
`example : Open.<File>.<Id> := <Id>_proof` and read `#print axioms <Id>_proof`.

Two tracks:
  constructive  -- every proof reports "does not depend on any axioms";
  classical     -- some proof depends on axioms, all of them among Lean's three standard
                   axioms (propext, Classical.choice, Quot.sound), as Mathlib allows.
Any other axiom (sorryAx, a new axiom, ...) fails the check.
The track is written to ci/_class.txt as one line: `constructive` or `classical: a, b`.
Usage: python3 ci/check_axioms.py [dir]   (default Contrib). Standard library only."""
import pathlib, re, subprocess, sys
IDS = {"O0": "PNP.O0", "O0eq": "PNP.O0eq", "O7": "PNP.O7", "Example": "PNP.Example", "G758": "Hodge.G758", "G510b": "Hodge.G510b", "G479c": "Hodge.G479c", "G795": "NS.G795", "G795cn": "NS.G795cn", "T39a": "BSD.T39a", "T39b": "BSD.T39b", "T39": "BSD.T39", "T45": "YangMills.T45", "HodgeConj": "HodgeF.HodgeConj", "NSFull": "NS.NSFull", "T39fullOrd": "BSDF.T39fullOrd", "T39full": "BSDF.T39full", "G479cQ": "Hodge.G479cQ", "T21": "Langlands.T21", "G4b2": "Langlands.G4b2", "HodgeConjR": "HodgeF.HodgeConjR", "G795cnR": "NS.G795cnR", "T39fullOrdR": "BSDF.T39fullOrdR", "T39fullR": "BSDF.T39fullR", "HodgeConjR2": "HodgeF.HodgeConjR2", "SC": "SCF.SC", "T45C": "YangMillsC.T45C", "HodgeConjR3": "HodgeF.HodgeConjR3", "HodgeConjR4": "HodgeF.HodgeConjR4", "HodgeConjR5": "HodgeF.HodgeConjR5", "G795cnR2": "NS.G795cnR2", "G795cnR3": "NS.G795cnR3", "T39fullOrdR2": "BSDF.T39fullOrdR2", "T39fullR2": "BSDF.T39fullR2", "T39fullOrdR3": "BSDF.T39fullOrdR3", "T39fullR3": "BSDF.T39fullR3"}
RETIRED = {"T39full": "T39fullR", "T39fullOrd": "T39fullOrdR", "HodgeConj": "HodgeConjR", "G795cn": "G795cnR"}
REVISED = {}
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def axioms_of(out, name):
    """None when the output has no #print axioms line for name; else the list of axioms."""
    if re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", out):
        return []
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", out, re.S)
    if m:
        return [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
    return None


src = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "Contrib")
bad, found, used = 0, 0, set()
for f in sorted(src.glob("*.lean")):
    mod = ".".join(f.with_suffix("").parts)
    b = subprocess.run(["lake", "build", mod], capture_output=True, text=True)
    if b.returncode != 0:
        print(b.stdout + b.stderr); print(f"FAIL build {f}"); bad = 1; continue
    for m in re.finditer(r"theorem\s+(\w+)_proof\b", f.read_text()):
        i = m.group(1)
        if i not in IDS: continue
        if i in REVISED:
            print(f"FAIL {i} in {f}: the statement {i} is under revision (replaced by {REVISED[i]}); proofs of it are not accepted"); bad = 1; continue
        if i in RETIRED:
            print(f"FAIL {i} in {f}: the statement {i} was replaced by {RETIRED[i]}; proofs of it are not accepted"); bad = 1; continue
        found += 1
        t = pathlib.Path("ci/_t.lean")
        t.write_text(f"import {mod}\nexample : Open.{IDS[i]} := {i}_proof\n#print axioms {i}_proof\n")
        r = subprocess.run(["lake", "env", "lean", str(t)], capture_output=True, text=True)
        out = r.stdout + r.stderr
        print(out)
        ax = axioms_of(out, f"{i}_proof")
        if r.returncode != 0 or "error" in out or ax is None:
            print(f"FAIL {i} in {f}"); bad = 1; continue
        extra = [a for a in ax if a not in STANDARD]
        if extra:
            print(f"FAIL {i} in {f}: axioms beyond {', '.join(STANDARD)}: {', '.join(extra)}"); bad = 1; continue
        used.update(ax)
        print(f"PASS {i} in {f} ({'constructive' if not ax else 'classical: ' + ', '.join(ax)})")
if found == 0 and src.name == "Contrib":
    print("no <Id>_proof theorem for a listed Id"); bad = 1
if not bad:
    cls = "constructive" if not used else "classical: " + ", ".join(a for a in STANDARD if a in used)
    pathlib.Path("ci/_class.txt").write_text(cls + "\n")
    print("TRACK " + cls)
sys.exit(bad)
