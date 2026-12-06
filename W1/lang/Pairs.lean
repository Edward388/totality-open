/-
  lang/Pairs — T43, cycle 357: the finite set {O} ∪ 𝔽_p² as a completely listed type with an injective code (G4 tool, part 2).

    prodL, sum_prodL     the product list and Σ over it = double sum
    complete_prod        Complete for 𝔽_p × 𝔽_p
    ptsL, complete_pts   Complete for Option (𝔽_p × 𝔽_p) (none = the point at infinity)
    code_inj             code(none) = 0, code(some (x, y)) = 1 + x + N·y is injective (N = p)
  With Orbit5.orbit5 this lets one count orbits of maps on E(𝔽_p) ∪ {O} ⊂ {O} ∪ 𝔽_p².
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Orbit5
import W1.lang.JacobiNorm

namespace Pairs

open FTAChain ZMod YMChain FiniteRecChain JacobMoment
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def prodL {A B : Type} : List A → List B → List (A × B)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ prodL as bs

theorem sum_map {A B : Type} (f : B → Int) (g : A → B) : ∀ l : List A, sumK LibInt.intR f (l.map g) = sumK LibInt.intR (fun a => f (g a)) l
  | [] => rfl
  | a :: as => by show LibInt.intR.add (f (g a)) (sumK LibInt.intR f (as.map g)) = LibInt.intR.add (f (g a)) _; rw [sum_map f g as]

theorem sum_prodL {A B : Type} (f : A × B → Int) (bs : List B) : ∀ as : List A,
    sumK LibInt.intR f (prodL as bs) = sumK LibInt.intR (fun a => sumK LibInt.intR (fun b => f (a, b)) bs) as
  | [] => rfl
  | a :: as => by
    show sumK LibInt.intR f (bs.map (fun b => (a, b)) ++ prodL as bs) = LibInt.intR.add _ _
    rw [sumK_append, sum_map, sum_prodL f bs as]

theorem dg_one {G : Type} [DecidableEq G] (a b : G) (h : a = b) : delta LibInt.intR a b = 1 := ite_pos' _ _ h
theorem dg_zero {G : Type} [DecidableEq G] (a b : G) (h : a ≠ b) : delta LibInt.intR a b = 0 := ite_neg' _ _ h

def pL : List (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) := prodL (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1))

theorem delta_pair (u v : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :
    delta LibInt.intR u v = delta LibInt.intR u.1 v.1 * delta LibInt.intR u.2 v.2 := by
  by_cases h1 : u.1 = v.1
  · by_cases h2 : u.2 = v.2
    · rw [dg_one u.1 v.1 h1, dg_one u.2 v.2 h2, dg_one u v (Prod.ext h1 h2)]; rfl
    · rw [dg_zero u.2 v.2 h2, dg_zero u v (fun e => h2 (congrArg Prod.snd e))]; show (0 : Int) = _ * 0; generalize delta LibInt.intR u.1 v.1 = a; lib_int
  · rw [dg_zero u.1 v.1 h1, dg_zero u v (fun e => h1 (congrArg Prod.fst e))]; show (0 : Int) = 0 * _; generalize delta LibInt.intR u.2 v.2 = a; lib_int

theorem complete_prod : Complete LibInt.intR (pL m) := fun z => by
  unfold pL
  rw [sum_prodL]
  rw [sumK_ext LibInt.intR _ (fun a => LibInt.intR.mul (delta LibInt.intR a z.1) 1) (fun a => by
    rw [sumK_ext LibInt.intR _ (fun b => LibInt.intR.mul (delta LibInt.intR a z.1) (delta LibInt.intR b z.2)) (fun b => delta_pair m (a, b) z), ← mul_sumK,
      show sumK LibInt.intR (fun b => delta LibInt.intR b z.2) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR z.2])]
  rw [← sumK_mul, show sumK LibInt.intR (fun a => delta LibInt.intR a z.1) (CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR z.1]
  rfl

theorem some_ne_none (u : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : (some u : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) ≠ none :=
  fun h => by cases h

def ptsL : List (Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) := none :: (pL m).map some

theorem complete_pts : Complete LibInt.intR (ptsL m) := fun z => by
  show LibInt.intR.add (delta LibInt.intR none z) (sumK LibInt.intR (fun P => delta LibInt.intR P z) ((pL m).map some)) = LibInt.intR.one
  rw [sum_map]
  cases z with
  | none =>
    rw [dg_one _ _ rfl, sumK_ext LibInt.intR _ (fun _ => (0 : Int)) (fun u => dg_zero _ _ (some_ne_none m u)), QuadDiagonal.zsum]
    rfl
  | some q =>
    rw [dg_zero _ _ (fun e => some_ne_none m q e.symm), sumK_ext LibInt.intR _ (fun u => delta LibInt.intR u q) (fun u => by
      by_cases h : u = q
      · rw [dg_one u q h, dg_one (some u) (some q) (by rw [h])]
      · rw [dg_zero u q h, dg_zero (some u) (some q) (fun e => h (Option.some.inj e))]), complete_prod m q]
    rfl

def code : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Nat
  | none => 0
  | some (x, y) => 1 + x.val + (2 * m + 1 + 1 + 1) * y.val

theorem code_inj (u v : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : code m u = code m v) : u = v := by
  cases u with
  | none => cases v with
    | none => rfl
    | some q =>
      have e : 0 = 1 + q.1.val + (2 * m + 1 + 1 + 1) * q.2.val := h
      exact absurd (e.trans (show 1 + q.1.val + (2 * m + 1 + 1 + 1) * q.2.val = Nat.succ (q.1.val + (2 * m + 1 + 1 + 1) * q.2.val) by lib_nat)) (fun e' => Nat.noConfusion e')
  | some p => cases v with
    | none =>
      have e : 1 + p.1.val + (2 * m + 1 + 1 + 1) * p.2.val = 0 := h
      exact absurd ((show Nat.succ (p.1.val + (2 * m + 1 + 1 + 1) * p.2.val) = 1 + p.1.val + (2 * m + 1 + 1 + 1) * p.2.val by lib_nat).trans e) (fun e' => Nat.noConfusion e')
    | some q =>
      have h' : Nat.succ (p.2.val * (2 * m + 1 + 1 + 1) + p.1.val) = Nat.succ (q.2.val * (2 * m + 1 + 1 + 1) + q.1.val) := by
        calc Nat.succ (p.2.val * (2 * m + 1 + 1 + 1) + p.1.val) = 1 + p.1.val + (2 * m + 1 + 1 + 1) * p.2.val := by lib_nat
          _ = 1 + q.1.val + (2 * m + 1 + 1 + 1) * q.2.val := h
          _ = _ := by lib_nat
      have e := Nat.succ.inj h'
      have h1 : p.1.val = q.1.val := Inf2e1.uniq_remG _ _ _ _ _ p.1.property q.1.property e
      have h2 : p.2.val = q.2.val := by
        rw [h1] at e
        have ei : Int.ofNat p.2.val * Int.ofNat (2 * m + 1 + 1 + 1) = Int.ofNat q.2.val * Int.ofNat (2 * m + 1 + 1 + 1) := by
          have := congrArg Int.ofNat e
          have e' : Int.ofNat p.2.val * Int.ofNat (2 * m + 1 + 1 + 1) + Int.ofNat q.1.val = Int.ofNat q.2.val * Int.ofNat (2 * m + 1 + 1 + 1) + Int.ofNat q.1.val := this
          calc _ = (Int.ofNat p.2.val * Int.ofNat (2 * m + 1 + 1 + 1) + Int.ofNat q.1.val) + -Int.ofNat q.1.val := by lib_int
            _ = (Int.ofNat q.2.val * Int.ofNat (2 * m + 1 + 1 + 1) + Int.ofNat q.1.val) + -Int.ofNat q.1.val := by rw [e']
            _ = _ := by lib_int
        exact Int.ofNat.inj (JacobiNorm.int_cancel _ _ (2 * m + 1 + 1) ei)
      exact congrArg some (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

end Pairs

#print axioms Pairs.sum_map
#print axioms Pairs.dg_one
#print axioms Pairs.dg_zero
#print axioms Pairs.some_ne_none
#print axioms Pairs.sum_prodL
#print axioms Pairs.delta_pair
#print axioms Pairs.complete_prod
#print axioms Pairs.complete_pts
#print axioms Pairs.code_inj
