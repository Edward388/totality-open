"""Check of a warm-up pull request (Warmup/OnePlusOne.lean only; practice, never merged).

1. the imports and the statement of Warmup.one_plus_one are those of the base branch;
2. the file builds;
3. `#print axioms Warmup.one_plus_one` reports no axioms.
On success writes ci/_warmup.txt with the pull request number given as the second argument.
Usage: python3 ci/check_warmup.py <base ref> <pull request number>. Standard library only."""
import pathlib, re, subprocess, sys

F = "Warmup/OnePlusOne.lean"
base_ref, pr = sys.argv[1], sys.argv[2]


def parts(txt):
    imports = re.findall(r"^import\s+\S+", txt, re.M)
    m = re.search(r"theorem\s+one_plus_one\s*:(.*?):=", txt, re.S)
    return imports, (" ".join(m.group(1).split()) if m else None)


base = subprocess.run(["git", "show", f"{base_ref}:{F}"], capture_output=True, text=True)
if base.returncode != 0:
    print(f"FAIL cannot read {F} on {base_ref}"); sys.exit(1)
bi, bs = parts(base.stdout)
hi, hs = parts(pathlib.Path(F).read_text())
if hs is None:
    print("FAIL no theorem one_plus_one"); sys.exit(1)
if bi != hi or bs != hs:
    print(f"FAIL the imports or the statement changed:\n  base: {bi} {bs}\n  here: {hi} {hs}"); sys.exit(1)
b = subprocess.run(["lake", "build", "Warmup.OnePlusOne"], capture_output=True, text=True)
out = b.stdout + b.stderr
print(out)
if b.returncode != 0 or re.search(r"\b(error|warning)\b", out):
    print("FAIL build (errors or warnings)"); sys.exit(1)
t = pathlib.Path("ci/_t.lean")
t.write_text("import Warmup.OnePlusOne\n#print axioms Warmup.one_plus_one\n")
r = subprocess.run(["lake", "env", "lean", str(t)], capture_output=True, text=True)
out = r.stdout + r.stderr
print(out)
if r.returncode != 0 or "'Warmup.one_plus_one' does not depend on any axioms" not in out:
    print("FAIL #print axioms Warmup.one_plus_one must report no axioms"); sys.exit(1)
if not re.fullmatch(r"\d+", pr):
    print("FAIL pull request number"); sys.exit(1)
pathlib.Path("ci/_warmup.txt").write_text(pr + "\n")
print("PASS warm-up")
