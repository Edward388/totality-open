/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 290. found/Owf290 -- one-way functions and pseudorandom generators are equivalent in
  RMN with advice (T332L, the HILL equivalence).

    * comp_of_easy: an RMN program computing G within polynomial fuel gives Comp G;
    * prg_owf_rmn: every PRGa G in RMN is strongly one-way with advice (Owf288.prg_owf_a with
      Owf289.dist_law_rmn), with no law as a premise;
    * owf_iff_prg: there is a computable, length-regular, strongly one-way f in RMN exactly when
      there is a PRGa in RMN (forward Owf285.owf_prg with G = Gpad f; backward prg_owf_rmn with
      f = G, Lf n = n + 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf289
import found.Owf285

namespace Found.Owf290

open Found.Pnp3 (PE pe)
open Found.Owf9 (PRGa)
open Found.Owf27 (StrongOWa)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)

theorem comp_of_easy (G : List Bool -> List Bool)
    (h : Exists fun pf : RMN.Prog => Exists fun e : PE => forall x, RMN.run pf (pe e x.length) x = some (G x)) :
    Comp G := by
  have ⟨pf, e, hp⟩ := h
  exact Exists.intro (pf.1 :: pf.2) (Exists.intro e hp)

theorem prg_owf_rmn (G : List Bool -> List Bool) (hp : PRGa RMN encN G) : StrongOWa RMN encN G :=
  Found.Owf288.prg_owf_a RMN encN G hp
    (Found.Owf289.dist_law_rmn G (comp_of_easy G hp.easy) hp.stretch)

/-- A one-way function in the form Owf285 uses: computable, output length a polynomially bounded
    function of the input length, strongly one-way with advice. -/
def OWFr (f : List Bool -> List Bool) : Prop :=
  Comp f /\ (Exists fun Lf : Nat -> Nat => Exists fun cf : PE =>
    (forall n x, x.length = n -> (f x).length = Lf n) /\ (forall n, Lf n <= pe cf n)) /\
  StrongOWa RMN encN f

theorem owf_iff_prg :
    (Exists fun f => OWFr f) <-> (Exists fun G => PRGa RMN encN G) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · have ⟨f, hf, ⟨Lf, cf, hlf, hLf⟩, hw⟩ := h
    exact Exists.intro (Found.Owf267.Gpad f) (Found.Owf285.owf_prg f hf Lf hlf cf hLf hw)
  · have ⟨G, hp⟩ := h
    refine Exists.intro G (And.intro (comp_of_easy G hp.easy) (And.intro ?_ (prg_owf_rmn G hp)))
    refine Exists.intro (fun n => n + 1) (Exists.intro (.add .x (.c 1)) (And.intro ?_ (fun _ => Nat.le_refl _)))
    intro n x hx
    rw [hp.stretch x, hx]

end Found.Owf290

#print axioms Found.Owf290.comp_of_easy
#print axioms Found.Owf290.prg_owf_rmn
#print axioms Found.Owf290.owf_iff_prg
