"""Shared helpers of the contribution checks (ci/check_contrib.py, ci/contrib_report.py, ci/contrib_deps.py).
Standard library only."""
import pathlib, re, subprocess

STANDARD = ["propext", "Classical.choice", "Quot.sound"]
ROOT = pathlib.Path(__file__).resolve().parent.parent


def folder_of(login):
    """The folder Contrib/<folder>/ of a GitHub account: '-' becomes '_' (Lean module names), and a name that
    starts with a digit gets the prefix u_."""
    f = login.replace("-", "_")
    return ("u_" + f) if f[:1].isdigit() else f


def tables():
    """IDS, REVISED, RETIRED of ci/check_axioms.py (kept up to date by the publishing script)."""
    ca = (ROOT / "ci/check_axioms.py").read_text()
    out = {}
    for name in ("IDS", "REVISED", "RETIRED"):
        m = re.search(r"^" + name + r" = \{(.*)\}$", ca, re.M)
        out[name] = dict(re.findall(r'"(\w+)":\s*"([\w.]+)"', m.group(1))) if m else {}
    return out["IDS"], out["REVISED"], out["RETIRED"]


def module_of(path):
    return ".".join(pathlib.Path(path).with_suffix("").parts)


def path_of(module):
    return module.replace(".", "/") + ".lean"


def contrib_files(root=ROOT):
    return sorted(str(p.relative_to(root)) for p in (root / "Contrib").rglob("*.lean"))


def decls(modules):
    """{module: [(theorem name, [axioms])]} from ci/decls.lean (modules must be built)."""
    res = {m: [] for m in modules}
    if not modules:
        return res, ""
    r = subprocess.run(["lake", "env", "lean", "--run", "ci/decls.lean"] + list(modules),
                       capture_output=True, text=True, cwd=ROOT)
    out = r.stdout + r.stderr
    if r.returncode != 0:
        raise RuntimeError("ci/decls.lean failed:\n" + out)
    for line in r.stdout.splitlines():
        p = line.split("\t")
        if len(p) == 4 and p[0] == "THM":
            res.setdefault(p[1], []).append((p[2], [a.strip() for a in p[3].split(",") if a.strip()]))
    return res, out


def track(axs):
    return "constructive" if not axs else "classical: " + ", ".join(a for a in STANDARD if a in axs)


def targets(text):
    """`Target:` lines of the leading comments of a file (an Open/ statement, or a step of a map in maps/)."""
    head = text.split("\nimport ", 1)[0] if "\nimport " in text else text[:4000]
    blocks = re.findall(r"/-.*?-/", head, re.S) + re.findall(r"/-.*?-/", text[:6000], re.S)[:2]
    seen, out = set(), []
    for b in blocks:
        for m in re.finditer(r"^\s*Target:\s*(.+?)\s*$", b, re.M):
            t = m.group(1)
            if t not in seen:
                seen.add(t); out.append(t)
    return out


def imports(text):
    return re.findall(r"^\s*import\s+(\S+)", text, re.M)


MAP_STEP = r"^\s*(?:/-[-!]?\s*)?Map step:\s*(none|([A-Z][A-Z0-9_]*)/([^\s/][^\s]*?))\s*(?:-/)?\s*$"


def map_step(text):
    """The line `Map step: <MAP>/<step>` (or `Map step: none`) of the first comments or docstring of a file:
    None when missing, "none", or (MAP, step) where maps/<MAP>.md is a map of the annex."""
    s = None
    for m in re.findall(r"/-.*?-/", text, re.S)[:3]:      # the header comments (a copyright block may come first)
        s = re.search(MAP_STEP, m, re.M)
        if s:
            break
    if not s:
        return None
    return "none" if s.group(1) == "none" else (s.group(2), s.group(3))
