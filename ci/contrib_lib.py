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


# ---- prize shares: the novelty rule (PRIZE.md, "Contributions must be new") --------------------------------------
_git = lambda *a: subprocess.run(["git"] + list(a), capture_output=True, text=True, cwd=ROOT).stdout


def utc(t):
    """An ISO time as a sortable UTC string."""
    import datetime
    return datetime.datetime.fromisoformat(t).astimezone(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def added(path):
    """(pull request number or None, ISO commit time) of the commit that added the file to main."""
    log = _git("log", "--diff-filter=A", "--format=%H%x09%cI%x09%s", "--", path).strip().splitlines()
    if not log:
        return None, "9999-12-31T23:59:59Z"     # not committed yet: later than everything
    _, date, subj = log[-1].split("\t", 2)
    m = re.search(r"\(#(\d+)\)\s*$", subj) or re.search(r"Merge pull request #(\d+)", subj)
    return (int(m.group(1)) if m else None), utc(date)


def proved_paragraph(text):
    """The text of a map file after "Proved along the way" and before its table of open steps."""
    i = text.find("Proved along the way")
    if i < 0:
        return ""
    j = text.find("\n|", i)
    return text[i:] if j < 0 else text[i:j]


def open_rows(text):
    return set(re.findall(r"^\|\s*([^|\s][^|]*?)\s*\|", text, re.M)) - {"Step"}


def step_proved(text, step):
    """True when the step is named in "Proved along the way" of the map text and is not a row of its open table."""
    if step in open_rows(text):
        return False
    return re.search(r"(?<![\w-])" + re.escape(step) + r"(?![\w-])", proved_paragraph(text)) is not None


_hist = {}
def map_history(mp, root=ROOT):
    """[(ISO commit time, text of maps/<mp>.md)] oldest first; the working copy last."""
    if mp not in _hist:
        out = []
        for line in reversed(_git("log", "--format=%H%x09%cI", "--", f"maps/{mp}.md").strip().splitlines()):
            h, t = line.split("\t")
            out.append((utc(t), _git("show", f"{h}:maps/{mp}.md")))
        f = root / "maps" / f"{mp}.md"
        if f.exists():
            out.append(("9999-12-31T23:59:59Z", f.read_text()))
        _hist[mp] = out
    return _hist[mp]


def proved_since(mp, step, history=None):
    """(time, text) of the first version of maps/<mp>.md that lists the step as proved along the way, else None."""
    for t, text in (history if history is not None else map_history(mp)):
        if step_proved(text, step):
            return t, text
    return None


def share_status(files, history=None):
    """Prize-share status of each contributed file. files: [{"path", "folder", "pr", "time", "map_step"}] with
    map_step "<MAP>/<step>" or None. Returns {path: status}:
      "counted"
      "excluded (already proved)"            the step was already in "Proved along the way" of its map when the
                                             file was merged (a contribution the main chain imported, named there
                                             as "PR #<n>", keeps counting)
      "excluded (step first done by #<n>)"   another contributor's earlier merged file has the same map step
    Files without a map step are counted. The panel decides disputed cases (PRIZE.md)."""
    st = {f["path"]: "counted" for f in files}
    alive = []
    for f in files:
        if f["map_step"]:
            mp, step = f["map_step"].split("/", 1)
            hist = history(mp) if history else map_history(mp)
            p = proved_since(mp, step, hist)
            if p and p[0] <= f["time"] and not (f["pr"] and re.search(r"PR #%d(?!\d)" % f["pr"], proved_paragraph(p[1]))):
                st[f["path"]] = "excluded (already proved)"
                continue
            alive.append(f)
    first = {}
    for f in sorted(alive, key=lambda f: (f["time"], f["path"])):
        first.setdefault(f["map_step"], f)
    for f in alive:
        g = first[f["map_step"]]
        if g["folder"] != f["folder"]:
            st[f["path"]] = "excluded (step first done by " + (f"#{g['pr']}" if g["pr"] else g["path"]) + ")"
    return st


def all_shares(root=ROOT):
    """share_status over every file of Contrib/ (merge order on main)."""
    fs = []
    for p in contrib_files(root):
        pr, t = added(p)
        ms = map_step((root / p).read_text())
        fs.append({"path": p, "folder": pathlib.Path(p).parts[1], "pr": pr, "time": t,
                   "map_step": None if ms in (None, "none") else f"{ms[0]}/{ms[1]}"})
    return share_status(fs)
