# Getting started

A practice run on one tiny file, `Warmup/OnePlusOne.lean`: prove 1 + 1 = 2 for the natural
numbers of the chain, build that file alone, check its axioms and open a pull request. It takes a
few minutes and shows you the whole workflow. The pull request is checked automatically and then
closed with a comment, not merged. After that, the open problems are in [OPEN.md](OPEN.md).

You need a GitHub account and `git`.

## 1. Install Lean

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh     # Linux / macOS
# Windows: https://github.com/leanprover/elan#installation
```

Open a new terminal afterwards. `elan` installs the Lean version pinned in `lean-toolchain` on first use.

## 2. Fork and clone

Press **Fork** at https://github.com/Edward388/totality-open, then

```bash
git clone https://github.com/<you>/totality-open
cd totality-open
git checkout -b warmup-<you>
```

Optional, for real contributions later: right after cloning (before you commit anything), download the
build of the chain made by the check of `main`, so that `lake build` only compiles your own files:

```bash
scripts/get_cache.sh
```

It downloads only when your checkout is a recent commit of `main` and your Lean is the version in
`lean-toolchain`; otherwise it downloads nothing and tells you why. The practice file below does
not need it (it builds in seconds either way).

## 3. Fill in the proof

`Warmup/OnePlusOne.lean` ends with

```lean
theorem one_plus_one : LibSemi.natS.add LibSemi.natS.one LibSemi.natS.one = 2 := by
  sorry
```

`LibSemi.natS` (in `lib/Semi.lean`) is the semiring of natural numbers used throughout the chain.
Replace `sorry` by a proof. Change nothing above `:=`: the statement and the imports must stay as
they are.

## 4. Build this file only

```bash
lake build Warmup.OnePlusOne
```

This compiles the file and the two chain files it imports; it takes a few seconds (plus the
one-time download of Lean). It must finish with `Build completed successfully` and no warning
(a remaining `sorry` shows up as a warning).

## 5. Check the axioms

```bash
printf 'import Warmup.OnePlusOne\n#print axioms Warmup.one_plus_one\n' > /tmp/ax.lean
lake env lean /tmp/ax.lean
```

The answer must be `'Warmup.one_plus_one' does not depend on any axioms`.

## 6. Open the pull request

```bash
git add Warmup/OnePlusOne.lean        # only this file
git commit -m "Warm-up: 1 + 1 = 2"
git push -u origin warmup-<you>
```

Open the link that `git push` prints and create the pull request against `Edward388/totality-open`,
branch `main`. The check runs the same three steps (build, unchanged statement, no axioms). When
it passes, the pull request is closed with the comment "Workflow confirmed ... Now on to the open
problems in OPEN.md". If it fails, it is closed with a link to the log: fix the file and open a
new one.

## Next

Real contributions follow the same steps with a file `Contrib/<Id>_<handle>.lean` proving an
entry of [OPEN.md](OPEN.md); the full rules are in [CONTRIBUTING.md](CONTRIBUTING.md).
