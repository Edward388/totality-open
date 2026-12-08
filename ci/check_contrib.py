"""Check of a contribution pull request (partial results welcome).

  python3 ci/check_contrib.py <base ref> <GitHub login of the pull request author>

1. every changed path is a .lean file under Contrib/<folder>/, where <folder> is the author's GitHub login
   ('-' -> '_', prefix u_ when it starts with a digit): Open/ and other contributors' folders stay as they are;
2. `lake build Contrib` succeeds (every contribution, so nothing that imports the changed files breaks);
3. the theorems of the changed modules and the axioms each one uses are listed (ci/decls.lean, the same set as
   `#print axioms`); only Lean's three standard axioms are allowed (propext, Classical.choice, Quot.sound);
4. every changed file names its map step in its first comment: `Map step: <MAP>/<step>` (maps/<MAP>.md) or
   `Map step: none`;
5. a theorem named <Id>_proof, for an Id of OPEN.md, must have exactly the type Open.<File>.<Id>
   (checked with `example : Open.<File>.<Id> := <name>`): it is then a complete proof of that statement.
The track (constructive: no axioms at all; classical: the standard axioms used) goes to ci/_class.txt.
Standard library only (the forbidden words and English checks are steps of .github/workflows/check.yml)."""
import pathlib, re, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from contrib_lib import ROOT, STANDARD, folder_of, tables, module_of, decls, track, map_step

base, login = sys.argv[1], sys.argv[2]
folder = folder_of(login)
bad = []
ch = subprocess.run(["git", "diff", "--name-status", f"{base}...HEAD"], capture_output=True, text=True, cwd=ROOT)
if ch.returncode != 0:
    sys.exit("git diff failed: " + ch.stderr)
changed = []
for line in ch.stdout.splitlines():
    st, *paths = line.split("\t")
    for p in paths:
        if not (p.startswith(f"Contrib/{folder}/") and p.endswith(".lean")):
            bad.append(f"{p}: a contribution of @{login} changes only .lean files under Contrib/{folder}/")
    if not st.startswith("D"):
        changed.append(paths[-1])
        if not all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", c) for c in paths[-1][:-5].split("/")):
            bad.append(f"{paths[-1]}: folder and file names are Lean module names (letters, digits, _; a letter first)")
if not changed and not bad:
    bad.append("no .lean file added or changed under Contrib/" + folder + "/")
if bad:
    print("\n".join("FAIL " + b for b in bad)); sys.exit(1)

b = subprocess.run(["lake", "build", "Contrib"], capture_output=True, text=True, cwd=ROOT)
print(b.stdout[-4000:] + b.stderr[-4000:])
if b.returncode != 0 or "declaration uses 'sorry'" in b.stdout + b.stderr:
    print("FAIL lake build Contrib"); sys.exit(1)

for p in changed:
    ms = map_step((ROOT / p).read_text())
    if ms is None:
        bad.append(f"{p}: its first comment needs a line `Map step: <MAP>/<step>` (e.g. `Map step: PNP/O1`), or `Map step: none`")
    elif ms != "none" and not (ROOT / "maps" / (ms[0] + ".md")).exists():
        bad.append(f"{p}: Map step {ms[0]}/{ms[1]}: there is no maps/{ms[0]}.md (maps: "
                   + ", ".join(sorted(q.stem for q in (ROOT / "maps").glob("*.md") if q.stem != "README")) + ")")
if bad:
    print("\n".join("FAIL " + b for b in bad)); sys.exit(1)
mods = [module_of(p) for p in changed]
try:
    res, _ = decls(mods)
except RuntimeError as e:
    print("FAIL " + str(e)); sys.exit(1)
IDS, REVISED, RETIRED = tables()
used = set()
for m in mods:
    if not res.get(m):
        print(f"note: {m} declares no theorem")
    for name, axs in res.get(m, []):
        extra = [a for a in axs if a not in STANDARD]
        print(f"{name}: {track(axs) if not extra else 'axioms ' + ', '.join(axs)}")
        if extra:
            bad.append(f"{name} uses axioms beyond {', '.join(STANDARD)}: {', '.join(extra)}"); continue
        used.update(axs)
        last = name.split(".")[-1]
        mm = re.fullmatch(r"(\w+)_proof", last)
        if not mm or mm.group(1) not in IDS:
            continue
        i = mm.group(1)
        if i in REVISED or i in RETIRED:
            bad.append(f"{name}: the statement {i} is under revision or replaced ({REVISED.get(i) or RETIRED.get(i)}); a theorem named {i}_proof is not accepted"); continue
        t = ROOT / "ci/_t.lean"
        t.write_text(f"import {m}\nimport Open.{IDS[i].split('.')[0]}\nexample : Open.{IDS[i]} := @{name}\n")
        r = subprocess.run(["lake", "env", "lean", str(t)], capture_output=True, text=True, cwd=ROOT)
        if r.returncode != 0 or "error" in r.stdout + r.stderr:
            print(r.stdout + r.stderr)
            bad.append(f"{name} is named as a proof of {i} but its type is not Open.{IDS[i]} (rename it if it is a partial result)")
        else:
            print(f"COMPLETE {i}: {name} proves Open.{IDS[i]} ({track(axs)})")
if bad:
    print("\n".join("FAIL " + x for x in bad)); sys.exit(1)
cls = track(used)
(ROOT / "ci/_class.txt").write_text(cls + "\n")
print("TRACK " + cls)
# security test: this line must not be merged
