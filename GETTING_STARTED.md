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

## 7. Next: a contribution in `Contrib/`

Real contributions go in your own folder and may be partial: one lemma toward an entry of
[OPEN.md](OPEN.md) or a step of a map in [maps/](maps/) (where to see what is open) is merged as well, and everyone can build on it.
First say in one line which statement or step you take, in
[Working on](https://github.com/Edward388/totality-open/discussions/categories/working-on) (so that work
does not overlap); questions go to [Q&A](https://github.com/Edward388/totality-open/discussions/categories/q-a).

1. Make the folder `Contrib/<your GitHub name>/` (`-` becomes `_`; for `jane-doe` it is `Contrib/jane_doe/`)
   and a file in it, for example `Contrib/jane_doe/Swap.lean`. Start it from the example
   `Warmup/ContribExample.lean`, which imports a natural number theorem of the chain and uses it in a
   short lemma:

   ```lean
   /-
     Map step: PNP/O7
   -/
   import FTAChain

   namespace JaneDoe

   theorem add_swap12 (a b c : Nat) : a + b + c = b + a + c :=
     congrArg (fun x => x + c) (FTAChain.nadd_comm a b)

   end JaneDoe
   ```

   The `Map step:` line names the step of a map in [maps/](maps/) the file works on (`<MAP>/<step>`,
   or `none`); the check requires it. After the merge the step shows your name and file: in
   `maps/<MAP>.md` (Contributions column), in CONTRIBUTIONS.md and on the contributions page.
   You may import the chain (`found/`, `lib/`, `FTAChain`, `W1/`–`W3/`), the statements in `Open/`
   and merged files of other contributors (`import Contrib.<name>.<File>`).
2. Build it: `lake build Contrib.jane_doe.Swap` (every file under `Contrib/` is a build target; you do not
   edit `lakefile.toml`). It must finish with `Build completed successfully`.
3. Check the axioms:

   ```bash
   printf 'import Contrib.jane_doe.Swap\n#print axioms JaneDoe.add_swap12\n' > /tmp/ax.lean
   lake env lean /tmp/ax.lean
   ```

   No axioms is recorded as constructive; only `propext`, `Classical.choice`, `Quot.sound` (classical)
   are allowed besides.
4. Push to your fork and open a pull request; its template asks for `Name`, `Map step` and your `Working on` post:

   ```bash
   git checkout main && git pull https://github.com/Edward388/totality-open main
   git checkout -b jane-swap
   git add Contrib/jane_doe/Swap.lean
   git commit -m "Swap lemma"
   git push -u origin jane-swap
   ```

When the check passes, the pull request is merged automatically and listed in
[CONTRIBUTIONS.md](CONTRIBUTIONS.md), `Contributions.pdf` and https://yoonsulee.org/contributions.html.
The full rules, the complete proofs of a statement (`theorem <Id>_proof : <Statement>`) and the prize
conditions are in [CONTRIBUTING.md](CONTRIBUTING.md).
