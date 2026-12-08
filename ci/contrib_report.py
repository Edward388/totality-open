"""Record of the merged contributions in Contrib/ (run by .github/workflows/contributions.yml on main).

  python3 ci/contrib_report.py [--no-lean]

Needs `lake build Contrib` done (unless --no-lean: then no theorem lists, for tests). Writes
  contributions.json   read by the web page /contributions (yoonsulee.org/contributions.html)
  CONTRIBUTIONS.md     the same, as a table on GitHub
  Contributions.tex    the source of Contributions.pdf (one chapter per contributor: theorem names and
                       #print axioms of each, then the files), made from Contrib/ only
Per file: the contributor (folder and the GitHub account of the pull request that added it), the name to show
(the line `Name: ...` of that pull request; `anonymous` hides it), the pull request and its merge date, the
`Target:` lines of the file (an Open/ statement or a step of a map in maps/), complete proofs of Open/ statements
(a theorem <Id>_proof whose type is Open.<File>.<Id>), the theorems with their axioms, and the contributors
whose files it imports (ci/contrib_deps.py), and its prize-share status under the novelty rule of PRIZE.md
(counted / excluded (already proved) / excluded (step first done by #<n>); ci/contrib_lib.share_status). Pull request data come from the GitHub API (GH_TOKEN, GITHUB_REPOSITORY).
Standard library only."""
import datetime, json, os, pathlib, re, subprocess, sys, urllib.request
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from contrib_lib import ROOT, STANDARD, tables, module_of, contrib_files, decls, track, targets, map_step, all_shares
from contrib_deps import walk

REPO = os.environ.get("GITHUB_REPOSITORY", "Edward388/totality-open")
BLOB = f"https://github.com/{REPO}/blob/main/"
no_lean = "--no-lean" in sys.argv


def git(*a):
    return subprocess.run(["git"] + list(a), capture_output=True, text=True, cwd=ROOT).stdout


_pr_cache = {}
def pr_info(n):
    if n in _pr_cache:
        return _pr_cache[n]
    info = None
    req = urllib.request.Request(f"https://api.github.com/repos/{REPO}/pulls/{n}",
                                 headers={"Accept": "application/vnd.github+json", "User-Agent": "contrib-report"})
    if os.environ.get("GH_TOKEN"):
        req.add_header("Authorization", "Bearer " + os.environ["GH_TOKEN"])
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            info = json.load(r)
    except Exception as e:
        print(f"note: pull request {n}: {e}")
    _pr_cache[n] = info
    return info


def clean_name(s):
    s = "".join(c for c in s if c.isalnum() or c in " .'-_@()")
    return " ".join(s.split())[:60]


def origin(path):
    """(pull request number or None, date) of the commit that added the file."""
    log = git("log", "--diff-filter=A", "--format=%H%x09%cI%x09%s", "--", path).strip().splitlines()
    if not log:
        return None, datetime.date.today().isoformat()
    h, date, subj = log[-1].split("\t", 2)
    m = re.search(r"\(#(\d+)\)\s*$", subj) or re.search(r"Merge pull request #(\d+)", subj)
    return (int(m.group(1)) if m else None), date[:10]


IDS, REVISED, RETIRED = tables()
files = contrib_files()
shares = all_shares()
mods = [module_of(p) for p in files]
res = {m: [] for m in mods}
if not no_lean and mods:
    res, _ = decls(mods)
people = {}
for p, m in zip(files, mods):
    folder = pathlib.Path(p).parts[1]
    text = (ROOT / p).read_text()
    n, date = origin(p)
    info = pr_info(n) if n else None
    who = people.setdefault(folder, {"folder": folder, "login": None, "name": None, "url": None, "files": []})
    if info and not who["login"]:
        login = info["user"]["login"]
        who["login"] = login; who["url"] = f"https://github.com/{login}"
        nm = re.search(r"^\s*Name:\s*(.+?)\s*$", info.get("body") or "", re.M | re.I)
        v = clean_name(nm.group(1)) if nm else ""
        if v.lower() in ("anonymous", "anon", "none"):
            who["name"] = "Anonymous contributor"; who["url"] = None
        else:
            who["name"] = v or "@" + login
    thms, complete = [], []
    for name, axs in res.get(m, []):
        thms.append({"name": name, "axioms": axs, "track": track(axs)})
        mm = re.fullmatch(r"(\w+)_proof", name.split(".")[-1])
        if mm and mm.group(1) in IDS and mm.group(1) not in REVISED and mm.group(1) not in RETIRED:
            # the pull request check accepted <Id>_proof only with the type Open.<File>.<Id>
            complete.append({"id": mm.group(1), "statement": "Open." + IDS[mm.group(1)], "theorem": name,
                             "track": track(axs)})
    deps = [k for k in walk(m) if k != folder]
    ms = map_step(text)
    who["files"].append({"path": p, "module": m, "url": BLOB + p, "targets": targets(text),
                         "map_step": None if ms in (None, "none") else f"{ms[0]}/{ms[1]}",
                         "complete": complete, "pr": n, "pr_url": f"https://github.com/{REPO}/pull/{n}" if n else None,
                         "merged": date, "theorems": thms, "imports_from": deps,
                         "share": shares.get(p, "counted")})
for who in people.values():
    if not who["name"]:
        who["name"] = who["folder"]
    who["files"].sort(key=lambda f: (f["merged"], f["path"]))
contributors = sorted(people.values(), key=lambda w: (min(f["merged"] for f in w["files"]), w["folder"]))
data = {"generated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "commit": git("rev-parse", "HEAD").strip(), "repository": REPO, "contributors": contributors}
(ROOT / "contributions.json").write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n")

# CONTRIBUTIONS.md
md = ["# Contributions", "",
      "Merged contributions in `Contrib/`, made by the check of `main` from `Contrib/` only (do not edit: "
      "`ci/contrib_report.py` writes this file). The same record as a PDF: the release "
      f"[Contributions.pdf](https://github.com/{REPO}/releases/download/contributions/Contributions.pdf); on the web: "
      "https://yoonsulee.org/contributions.html. These results are not part of the main chain unless the author "
      "brings one in (with the contributor's name).", "",
      "Prize share: contributions must be new ([PRIZE.md](PRIZE.md)). A file whose map step was already listed as "
      "\"Proved along the way\" in [maps/](maps/) when it was merged is marked *excluded (already proved)*; when "
      "two contributors work on the same map step, the earlier merged one counts and the later is marked "
      "*excluded (step first done by #n)*. Excluded files stay merged and can be imported. The panel decides "
      "disputed cases.", ""]
if not contributors:
    md += ["No contributions yet — see [GETTING_STARTED.md](GETTING_STARTED.md).", ""]
else:
    md += ["| Contributor | File | Map step | Target | Theorems (#print axioms) | Prize share | Merged | Pull request |", "|---|---|---|---|---|---|---|---|"]
    for w in contributors:
        who = f"[{w['name']}]({w['url']})" if w["url"] else w["name"]
        for f in w["files"]:
            tg = "; ".join([f"**complete proof of `{c['statement']}`**" for c in f["complete"]] + [f"`{t}`" for t in f["targets"]]) or "—"
            th = "<br>".join(f"`{t['name']}` ({t['track']})" for t in f["theorems"]) or "—"
            pr = f"[#{f['pr']}]({f['pr_url']})" if f["pr"] else "—"
            stp = f"[{f['map_step']}](maps/{f['map_step'].split('/')[0]}.md)" if f["map_step"] else "—"
            md.append(f"| {who} | [{f['path']}]({f['path']}) | {stp} | {tg} | {th} | {f['share'] if f['share'] == 'counted' else '**' + f['share'] + '**'} | {f['merged']} | {pr} |")
    md.append("")
(ROOT / "CONTRIBUTIONS.md").write_text("\n".join(md))

# Contributions.tex
def esc(s):
    rep = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "#": r"\#", "$": r"\$", "%": r"\%", "&": r"\&",
           "_": r"\_", "^": r"\textasciicircum{}", "~": r"\textasciitilde{}"}
    return "".join(rep.get(c, c) for c in s)
def url(u):
    return "\\url{" + "".join(c for c in u if c not in "{}\\%#") + "}"
T = [r"\documentclass[11pt]{report}", r"\usepackage[margin=2.2cm]{geometry}", r"\usepackage{fontspec}",
     r"\setmainfont{DejaVuSerif.ttf}[Path=/usr/share/fonts/truetype/dejavu/,BoldFont=DejaVuSerif-Bold.ttf]",
     r"\setmonofont{DejaVuSansMono.ttf}[Path=/usr/share/fonts/truetype/dejavu/,Scale=0.85]",
     r"\usepackage{longtable,booktabs,array,fancyvrb,xurl}", r"\usepackage[hidelinks]{hyperref}",
     r"\title{Contributions to the open problems}",
     r"\author{" + esc(REPO) + r", \texttt{Contrib/} at commit \texttt{" + data["commit"][:12] + "}}",
     r"\date{" + data["generated"] + "}", r"\begin{document}", r"\maketitle",
     "This record is made automatically from the folder \\texttt{Contrib/} of " + url(f"https://github.com/{REPO}")
     + " alone: one chapter per contributor, each theorem with the axioms reported by \\texttt{\\#print axioms} "
     "(constructive: none; classical: some of propext, Classical.choice, Quot.sound), then the files. "
     "It is not part of the main text; results enter the main chain only when the author brings them in, "
     "with the contributor's name.", ""]
if not contributors:
    T.append(r"\bigskip\noindent No contributions yet --- see GETTING\_STARTED.md.")
else:
    T.append(r"\tableofcontents")
for w in contributors:
    T.append(r"\chapter{" + esc(w["name"]) + "}")
    if w["url"]:
        T.append("GitHub: " + url(w["url"]) + r"\par")
    T.append(r"Folder: \texttt{Contrib/" + esc(w["folder"]) + r"/}\par")
    for f in w["files"]:
        T.append(r"\section{" + esc(f["path"]) + "}")
        T.append("Merged " + f["merged"] + (", pull request " + url(f["pr_url"]) if f["pr_url"] else "") + r".\par")
        for c in f["complete"]:
            T.append(r"\textbf{Complete proof of \texttt{" + esc(c["statement"]) + r"}} (" + esc(c["track"]) + r").\par")
        if f["map_step"]:
            T.append(r"Map step: \texttt{" + esc(f["map_step"]) + r"}\par")
        T.append(r"Prize share: " + esc(f["share"]) + r"\par")
        for t in f["targets"]:
            T.append(r"Target: \texttt{" + esc(t) + r"}\par")
        if f["imports_from"]:
            T.append(r"Imports results of: " + esc(", ".join(f["imports_from"])) + r"\par")
        if f["theorems"]:
            T += [r"\begin{longtable}{>{\raggedright\arraybackslash}p{0.55\linewidth}>{\raggedright\arraybackslash}p{0.38\linewidth}}",
                  r"\toprule Theorem & \texttt{\#print axioms} \\ \midrule \endfirsthead", r"\toprule Theorem & \texttt{\#print axioms} \\ \midrule \endhead"]
            for t in f["theorems"]:
                T.append(r"\texttt{" + esc(t["name"]) + "} & " + (esc(", ".join(t["axioms"])) if t["axioms"] else "no axioms") + r" \\")
            T.append(r"\bottomrule \end{longtable}")
        else:
            T.append(r"No theorems.\par")
        T.append(r"\VerbatimInput[fontsize=\footnotesize,numbers=left,frame=single]{" + f["path"] + "}")
T.append(r"\end{document}")
(ROOT / "Contributions.tex").write_text("\n".join(T) + "\n")
print(f"{len(contributors)} contributors, {len(files)} files; wrote contributions.json, CONTRIBUTIONS.md, Contributions.tex")
