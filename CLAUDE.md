# Guide for AI agents (and people) working in this repository

Full chain: [github.com/Edward388/totality-chain](https://github.com/Edward388/totality-chain) holds every committed Lean file of the main chain (one Lake project per working copy, the same version as the paper's Lean appendix); clone it and run `lake build` to check any proof and `#print axioms` to see its axioms.

## Build
1. `scripts/get_cache.sh` (downloads the build of main for your checkout, if one exists)
2. `lake build` (about 20 seconds with the cache)

Use the Lean version pinned in `lean-toolchain` as it is; do not change it.

## What is open
- [OPEN.md](OPEN.md): the open problems; their fixed Lean statements are in `Open/`.
- `maps/<area>.md` (for example [maps/PNP.md](maps/PNP.md)): the open steps of each part, where each is blocked, and the material needed.

## How to contribute
- Add new `.lean` files only under `Contrib/<your GitHub name>/` (a `-` in the name becomes `_`).
- The first docstring or comment of each file has the line `Map step: <MAP>/<step>` (for example `Map step: PNP/O1`), or `Map step: none`.
- No `sorry`, `admit` or new `axiom`.
- Contributions must be new. Work that redoes, restates, renames or rearranges something already proved — in the main chain (see "Proved along the way" in maps/) or in an earlier merged contribution — may still be merged, but it is excluded when prize shares are computed. If two contributors prove the same step independently, the earlier merged one counts. The panel decides disputed cases.
- Do not edit `Open/`, `ci/`, `.github/`, `lakefile.toml`, or any other folder (including other contributors' folders). A pull request that changes anything outside your own `Contrib/` folder is not merged automatically.

## Check before opening a pull request
1. `lake build` with no errors.
2. `#print axioms` on each theorem. Constructive proofs (no axioms) and classical proofs (only the standard axioms `propext`, `Classical.choice`, `Quot.sound`) are both accepted; the track is recorded.

## Partial steps
Partial steps are welcome and count toward the prize ([PRIZE.md](PRIZE.md)). See [CONTRIBUTIONS.md](CONTRIBUTIONS.md) for what others have already merged, and import it instead of redoing it.

## Ask or claim a step
GitHub Discussions: [Q&A](https://github.com/Edward388/totality-open/discussions/categories/q-a) for questions, [Ideas](https://github.com/Edward388/totality-open/discussions/categories/ideas) for suggestions, [Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on) to claim the step you are doing.
