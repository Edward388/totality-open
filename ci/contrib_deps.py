"""Contributors a final theorem depends on, read from the import graph (PRIZE.md: the prize is divided among all
contributors whose merged work the final proof depends on).

  python3 ci/contrib_deps.py <module>            e.g. Contrib.alice.Final
  python3 ci/contrib_deps.py --selftest          check the graph walk on a made-up tree (no Lean needed)

Prints one line per contributor folder of Contrib/ reached from <module> by `import` lines (the module's own
folder included): the folder, its share status, and the files of that folder on the way, each with its status.
Modules outside Contrib/ (the chain copies, Open/) are followed but credit no one.

Novelty rule (PRIZE.md, "Contributions must be new"): a file counts toward the shares only if its map step was not
already in "Proved along the way" of maps/<MAP>.md when it was merged ("excluded (already proved)") and no other
contributor merged a file on the same map step earlier ("excluded (step first done by #<n>)"). A folder is
"counted" when at least one of its files on the way counts. The panel decides disputed cases. Standard library only."""
import json, pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from contrib_lib import ROOT, imports, path_of, share_status, all_shares


def walk(module, root=ROOT):
    """{folder: [modules of that folder reached]} over the transitive imports of module."""
    seen, todo, out = set(), [module], {}
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        f = root / path_of(m)
        if not f.exists():
            continue          # Init, Lean, Std: not files of this repository
        parts = m.split(".")
        if parts[0] == "Contrib" and len(parts) >= 3:
            out.setdefault(parts[1], []).append(m)
        todo += imports(f.read_text())
    return {k: sorted(v) for k, v in sorted(out.items())}


def selftest():
    with tempfile.TemporaryDirectory() as d:
        r = pathlib.Path(d)
        files = {
            "Contrib/alice/Final.lean": "import Contrib.bob.Step\nimport found.X\n",
            "Contrib/bob/Step.lean": "import Contrib.carol.Lemma\nimport Contrib.bob.Aux\n",
            "Contrib/bob/Aux.lean": "import lib.Semi\n",
            "Contrib/carol/Lemma.lean": "import Init\n",
            "Contrib/dave/Unused.lean": "import Contrib.alice.Final\n",
            "found/X.lean": "import Contrib.erin.NotCredited\n",   # the chain never imports Contrib; walked anyway
            "Contrib/erin/NotCredited.lean": "",
            "lib/Semi.lean": "",
        }
        for p, t in files.items():
            (r / p).parent.mkdir(parents=True, exist_ok=True); (r / p).write_text(t)
        got = walk("Contrib.alice.Final", r)
        want = {"alice": ["Contrib.alice.Final"], "bob": ["Contrib.bob.Aux", "Contrib.bob.Step"],
                "carol": ["Contrib.carol.Lemma"], "erin": ["Contrib.erin.NotCredited"]}
        assert got == want, got
        assert "dave" not in got
        assert walk("Contrib.carol.Lemma", r) == {"carol": ["Contrib.carol.Lemma"]}
    # novelty rule
    old = "# X\n\nProved along the way: S1 (`a/B`), S4 (imported from annex PR #7).\n\n| Step | What |\n|---|---|\n| S2 | x |\n| S3 | y |\n"
    new = old.replace("S4 (", "S4, S3x (")
    hist = {"M": [("2026-01-01T00:00:00Z", old), ("2026-03-01T00:00:00Z", new)]}
    F = lambda path, folder, pr, t, ms: {"path": path, "folder": folder, "pr": pr, "time": t, "map_step": ms}
    fs = [F("a", "alice", 1, "2026-02-01T00:00:00Z", "M/S1"),    # S1 proved before: excluded
          F("b", "bob", 2, "2026-02-01T00:00:00Z", "M/S2"),      # first on S2
          F("c", "carol", 3, "2026-02-02T00:00:00Z", "M/S2"),    # later on S2: excluded
          F("b2", "bob", 4, "2026-02-03T00:00:00Z", "M/S2"),     # bob again on his own step: counted
          F("d", "dave", 7, "2026-02-01T00:00:00Z", "M/S4"),     # the imported PR #7 keeps counting
          F("e", "erin", 8, "2026-02-01T00:00:00Z", "M/S3x"),    # merged before S3x was proved: counted
          F("f", "fay", 9, "2026-04-01T00:00:00Z", "M/S3x"),     # after: excluded (already proved)
          F("g", "gus", None, "2026-02-01T00:00:00Z", None)]     # no map step: counted
    got = share_status(fs, history=lambda mp: hist[mp])
    want = {"a": "excluded (already proved)", "b": "counted", "c": "excluded (step first done by #2)",
            "b2": "counted", "d": "counted", "e": "counted", "f": "excluded (already proved)", "g": "counted"}
    assert got == want, got
    print("selftest PASS")


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        selftest(); sys.exit(0)
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 1:
        print(__doc__); sys.exit(2)
    res = walk(args[0])
    st = {".".join(pathlib.Path(p).with_suffix("").parts): v for p, v in all_shares().items()}
    out = {}
    for k, v in res.items():
        fs = {m: st.get(m, "counted") for m in v}
        out[k] = {"status": "counted" if "counted" in fs.values() else "excluded", "files": fs}
    if "--json" in sys.argv:
        print(json.dumps(out)); sys.exit(0)
    for k, o in out.items():
        print(f"{k}\t{o['status']}\t" + ", ".join(f"{m} [{s}]" for m, s in o["files"].items()))
