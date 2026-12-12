# AXIOM_SOURCES — where each logical principle comes from in the chain

The source is work/AXIOM_SOURCES.md of the main chain; the open annex
(github.com/Edward388/totality-open, AXIOM_SOURCES.md) and the shared library of the
chain's windows (lib_shared) hold copies, refreshed from it. File paths are paths of the
main chain (found/…, agda/…).

Mathlib bridge: github.com/Edward388/totality-bridge matches the chain's definitions to
Mathlib's; Mathlib results enter the chain as hypotheses-to-conclusions ("C → X"), with the
source of each principle in the entries below.

Rule: a theorem that needs one of these principles takes it as a hypothesis
("C → X"), never as a global `axiom` and never through Lean's built-in
`Classical.choice` / `propext` / `Quot.sound` / `funext`; `#print axioms` stays empty.
Its docstring names the entry, e.g. `-- principle: AXIOM_SOURCES#AS-LEM`.
This rule is for the chain's own files; proofs contributed through the open annex may use
Lean's three standard axioms (the classical track) and are recorded as classical.

Each entry: **Derived at** (where the chain obtains the principle from something
else, Lean or not) and **Lean hypothesis names** (how a theorem receives it).

## AS-LEM — excluded middle (p ∨ ¬p), double-negation elimination
- Derived at: found/Setoid.lean `SetoidModel.ac_lem` (Diaconescu: setoid AC ⇒ LEM, T87);
  found/Epsilon.lean `Epsilon.diaconescu` (extensional ε on Bool ⇒ LEM, T214);
  found/HOIL.lean `boolean_iff_lem` (LEM ⟺ Ω Boolean, T114);
  found/ETCS.lean `lem_of_ac` (T107); found/Classical.lean (classical derivability = intuitionistic + DNE,
  Gödel–Gentzen, T66); found/FOClassical.lean (2-valued first-order completeness, T208).
- Lean hypothesis names: `(lem : ∀ p : Prop, p ∨ ¬ p)` (ZF, HOL, Epsilon, Markov, Plural,
  MetaFrameworks); `K : CP.Classical'` field `K.lem` (found/ClassicalPoint.lean; used by 178 files);
  `Prp.Boolean OmegaHA` (HOIL, ETCS `boolean_of`); a single instance `(lem : A ∨ ¬A)` or `(lem : A ∨ ∃ L, …)` for one
  case split (found/Pnp794.lean `kannan`, found/Pnp1080.lean `kannan_rm2`: "NP has small circuits or not").

## AS-AC — choice (choice function / choice operator, dependent choice, König, Zorn)
- Derived at: found/Epsilon.lean `Epsilon.choice` (ε-operator ⇒ choice functions, T214);
  found/Setoid.lean `sigma_choice` (type-theoretic AC from Σ, free; T87);
  found/Cardinal.lean (well-order from the choice operator), found/Zorn.lean `zorn`, found/WellOrder.lean,
  found/WKL.lean `wkl`, found/Fan.lean `fan` (König), found/BarInd.lean `bar_induction` (dependent choice):
  all inside the classical point.
- Lean hypothesis names: `K : CP.Classical'` fields `K.ch`, `K.ch_spec`, `K.ch_ext`;
  `(ac : SetoidModel.SetoidAC)` / `(hAC : SetoidAC)` (Setoid, ETCS, ZF `zfc_condition`);
  `(E : Eps D)` with `Extensional E` (Epsilon).

## AS-PE — propositional extensionality ((p ↔ q) → p = q)
- Derived at: found/OTT.lean `OTT.prop_ext_obs` (observational equality on Ω, definitional, T121);
  found/HOL.lean `bool_ext` (T205); found/CoreBridges.lean `omega_is_core` (Ω of the core is (Prop, ↔)).
  Outside Lean: agda/Hits.agda `isProp→PathP` / `isProp→isSet` (cubical paths; propositional
  equality of props from univalence, agda/Univalence.agda `ua`).
- Lean hypothesis names: none needed — Ω is the setoid (Prop, ↔) (found/Core.lean `OmegaU`, found/Topos.lean `OmegaS`), so
  `↔` is the equality; a theorem that really needs `p = q` takes `(pe : ∀ p q : Prop, (p ↔ q) → p = q)`.

## AS-FE — function extensionality
- Derived at: found/Setoid.lean `setoid_funext`, found/OTT.lean `OTT.funext_obs` (setoid/observational
  equality, definitional); found/CCC.lean `funCurryResp_iff_funext` (Fun is CCC ⟺ FunExt, T62).
  Outside Lean: agda/HitPaths.agda `funExt` (line 25: `funExt h i a = h a i`, cubical, `--safe`).
- Lean hypothesis names: `(fe : FunExt)` with `CCC.FunExt` (found/CCC.lean:176); otherwise pointwise
  congruence lemmas instead of `funext`.

## AS-QUOT — quotients (Quot.sound, effective quotients)
- Derived at: found/Core.lean `Core.quot` / `Core.proj` (§4, quotient of a setoid by any coarser
  equivalence — one of the seven operations); found/Setoid.lean `SetoidModel.quot`;
  found/CoreBridges.lean `quot_is_core`. Outside Lean: agda/Hits.agda `_/_` (set quotient HIT, line 94),
  `quotElimProp`, `quotUniversal≃` (line 127); `∥_∥` propositional truncation (line 68).
- Lean hypothesis names: none needed — quotients are setoids (`Coarser X`), equality is the relation;
  Lean's `Quot`/`Quotient` is not used.

## AS-UA — univalence (listed for completeness)
- Derived at: agda/Univalence.agda `ua`, `uaβ` (Glue, `--safe`); Lean: found/OP5–OP7 (`ua_beta`, `uaPath`,
  `uaU_beta`) in the interval coordinate; found/HoTTLines.lean `not_univalent` (Lean's Eq is not univalent).
- Lean hypothesis names: the interval structure `J : Interval` (found/OrtonPitts.lean:28; used in found/HoTTLines.lean, OP1–OP7).
