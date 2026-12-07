"""Contributors a final theorem depends on, read from the import graph (PRIZE.md: the prize is divided among all
contributors whose merged work the final proof depends on).

  python3 ci/contrib_deps.py <module>            e.g. Contrib.alice.Final
  python3 ci/contrib_deps.py --selftest          check the graph walk on a made-up tree (no Lean needed)

Prints one line per contributor folder of Contrib/ reached from <module> by `import` lines (the module's own
folder included), with the files of that folder on the way. Modules outside Contrib/ (the chain copies, Open/)
are followed but credit no one. Standard library only."""
import json, pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from contrib_lib import ROOT, imports, path_of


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
    print("selftest PASS")


if __name__ == "__main__":
    if sys.argv[1:] == ["--selftest"]:
        selftest(); sys.exit(0)
    if len(sys.argv) != 2:
        print(__doc__); sys.exit(2)
    res = walk(sys.argv[1])
    if "--json" in sys.argv:
        print(json.dumps(res)); sys.exit(0)
    for k, v in res.items():
        print(f"{k}\t{', '.join(v)}")
