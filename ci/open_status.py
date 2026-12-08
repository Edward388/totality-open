"""OPEN.md status of the entries proved completely by a merged contribution.

  python3 ci/open_status.py contributions.json

An entry's status changes only when a merged file holds a complete proof of its Open/ statement (a theorem
<Id>_proof of type Open.<File>.<Id>, accepted by ci/check_contrib.py): the status cell of its row becomes
`proved (constructive|classical) — Contrib/<folder>/<file>.lean`. Partial results do not change OPEN.md.
The prize conditions (PRIZE.md) are unchanged. Standard library only."""
import json, pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
data = json.loads(pathlib.Path(sys.argv[1]).read_text())
done = {}
for w in data["contributors"]:
    for f in w["files"]:
        for c in f["complete"]:
            if c["id"] == "Example":      # the format example, already proved in the chain
                continue
            tr = "constructive" if c["track"] == "constructive" else "classical"
            # a constructive proof is the stronger record; otherwise the first one merged
            if c["id"] not in done or (tr == "constructive" and not done[c["id"]][0] == "constructive"):
                done[c["id"]] = (tr, f["path"])
p = root / "OPEN.md"
L = p.read_text().split("\n")
for k, l in enumerate(L):
    if not l.startswith("| "):
        continue
    c = [x.strip() for x in l.strip().strip("|").split("|")]
    if len(c) > 3 and c[0] in done and (c[1].startswith("statement ready") or c[1].startswith("proved")):
        tr, path = done[c[0]]
        c[1] = f"proved ({tr}) — [{path}]({path})"
        L[k] = "| " + " | ".join(c) + " |"
new = "\n".join(L)
if new != p.read_text():
    p.write_text(new); print("OPEN.md: " + ", ".join(f"{i} proved" for i in done))
else:
    print("OPEN.md unchanged")
