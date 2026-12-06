/-
  lang/CubicInst — T43, cycle 146: 𝔽_{p³} = 𝔽_p[∛c] (p = 2r + 3 = 3m + 1, c a non-cube) as a finite field of the interface.

    prodL, comp_prodL, card_prodL      the p³ triples, listed once each
    ivC, ivC_mul                       inverses from CubicField.inverse3
    fermatC                            x^(p³−1) = 1                          (FiniteField.unit_pow)
    ffc                                the FF structure                       (MkFF)
  So every FF theorem (character sums, cubic Jacobsthal sums, primitive roots, Hasse invariants) holds over 𝔽_{p³}.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.CubicField
import W1.lang.QuadExt
import W1.lang.CMInert
import W1.lang.GaussSplit
import W1.lang.Fp2

namespace CubicInst

open FTAChain ZMod YMChain FiniteRecChain Frobenius

abbrev Z := LibInt.intR

def prodL {A B : Type} (l2 : List B) : List A → List (A × B)
  | [] => []
  | a :: l => l2.map (fun b => (a, b)) ++ prodL l2 l

theorem sum_prodL {A B : Type} (l2 : List B) (G : A × B → Int) : ∀ l : List A,
    sumK Z G (prodL l2 l) = sumK Z (fun a => sumK Z (fun b => G (a, b)) l2) l
  | [] => rfl
  | a :: l => by
    show sumK Z G (l2.map (fun b => (a, b)) ++ prodL l2 l) = _
    rw [CMInert.sumK_app', sum_prodL l2 G l, QuadExt.sumK_map]
    rfl

theorem delta_prod {A B : Type} [DecidableEq A] [DecidableEq B] (y z : A × B) :
    delta Z y z = delta Z y.1 z.1 * delta Z y.2 z.2 := by
  unfold delta
  by_cases h1 : y.1 = z.1
  · by_cases h2 : y.2 = z.2
    · rw [ite_pos' _ _ (Prod.ext h1 h2), ite_pos' _ _ h1, ite_pos' _ _ h2]; rfl
    · rw [ite_neg' _ _ (fun e => h2 (congrArg Prod.snd e)), ite_pos' _ _ h1, ite_neg' _ _ h2]; rfl
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]; exact (DetChain.zero_mul' Z _).symm

theorem comp_prodL {A B : Type} [DecidableEq A] [DecidableEq B] (l1 : List A) (l2 : List B)
    (h1 : Complete Z l1) (h2 : Complete Z l2) : Complete Z (prodL l2 l1) := fun z => by
  rw [sum_prodL]
  have pt : ∀ a, sumK Z (fun b => delta Z (a, b) z) l2 = delta Z a z.1 := fun a => by
    rw [sumK_ext Z _ (fun b => Z.mul (delta Z a z.1) (delta Z b z.2)) (fun b => delta_prod (a, b) z), ← mul_sumK, h2 z.2]
    show delta Z a z.1 * 1 = _; lib_int
  rw [sumK_ext Z _ _ pt]
  exact h1 z.1

theorem card_prodL {A B : Type} (l1 : List A) (l2 : List B) (q1 q2 : Int)
    (h1 : sumK Z (fun _ => (1 : Int)) l1 = q1) (h2 : sumK Z (fun _ => (1 : Int)) l2 = q2) :
    sumK Z (fun _ => (1 : Int)) (prodL l2 l1) = q1 * q2 := by
  rw [sum_prodL, sumK_ext Z _ (fun _ => q2) (fun _ => h2)]
  rw [show sumK Z (fun _ => q2) l1 = Z.mul q2 (sumK Z (fun _ => (1 : Int)) l1) by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun _ => by show _ = q2 * 1; lib_int) _, h1]
  show q2 * q1 = q1 * q2; lib_int

section Inst
variable (r : Nat) (c : Zp (2 * r + 1 + 1)) (m : Nat)

theorem cube_form : (2 * r + 1 + 1 + 1) * ((2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1)) = 2 * ((4 * r * r * r + 18 * r * r + 27 * r + 12) + 1) + 1 := by lib_nat

theorem compT : Complete Z (prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) :=
  comp_prodL _ _ (CMInert.complete_allZ (2 * r + 1 + 1) Z) (comp_prodL _ _ (CMInert.complete_allZ (2 * r + 1 + 1) Z) (CMInert.complete_allZ (2 * r + 1 + 1) Z))

theorem cardT : sumK Z (fun _ => (1 : Int)) (prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) = Int.ofNat (2 * ((4 * r * r * r + 18 * r * r + 27 * r + 12) + 1) + 1) := by
  rw [card_prodL _ _ _ _ (Fp2.sum_one_n (2 * r + 1) (2 * r + 1 + 1 + 1)) (card_prodL _ _ _ _ (Fp2.sum_one_n (2 * r + 1) (2 * r + 1 + 1 + 1)) (Fp2.sum_one_n (2 * r + 1) (2 * r + 1 + 1 + 1))),
    ← cube_form]
  rfl

def ivC (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) :=
  (Cubic.cubic (ring (2 * r + 1 + 1)) c).mul ((Cubic.cubic (ring (2 * r + 1 + 1)) c).mul (pw (Cubic.cubic (ring (2 * r + 1 + 1)) c) x (2 * r + 1 + 1 + 1)) (pw (Cubic.cubic (ring (2 * r + 1 + 1)) c) x ((2 * r + 1 + 1 + 1) * (2 * r + 1 + 1 + 1))))
    (pw (ring (2 * r + 1 + 1)) (CubicField.Nm (2 * r + 1) c x).1 (2 * r + 1), (ring (2 * r + 1 + 1)).zero, (ring (2 * r + 1 + 1)).zero)

theorem fermatC (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (hJ : 2 * r + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * r + 1 + 1)).zero) (hω : (Frobenius.pw (ring (2 * r + 1 + 1)) c m) ≠ (ring (2 * r + 1 + 1)).one) (x : Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) (hx : x ≠ (Cubic.cubic (ring (2 * r + 1 + 1)) c).zero) :
    pw (Cubic.cubic (ring (2 * r + 1 + 1)) c) x (2 * ((4 * r * r * r + 18 * r * r + 27 * r + 12) + 1)) = (Cubic.cubic (ring (2 * r + 1 + 1)) c).one := by
  have hc : ∀ z, FinList.cnt z (prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) = 1 := fun z => Int.ofNat.inj ((FinList.cnt_int z _).symm.trans (compT r z))
  have hl := FinList.len_nzL (Cubic.cubic (ring (2 * r + 1 + 1)) c).zero (prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)))
  have hlen : ((prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)))).length = 2 * ((4 * r * r * r + 18 * r * r + 27 * r + 12) + 1) + 1 :=
    Int.ofNat.inj ((FinList.len_int _).symm.trans (cardT r))
  rw [hc, hlen] at hl
  rw [← Nat.succ.inj hl]
  apply FiniteField.unit_pow (Cubic.cubic (ring (2 * r + 1 + 1)) c) (CubicField.nozd3 (2 * r + 1) c m hpr hJ hc0 hω) (ivC r c)
    (fun y hy => by unfold ivC; rw [(Cubic.cubic (ring (2 * r + 1 + 1)) c).mul_comm]; exact CubicField.inverse3 (2 * r + 1) c m hpr hJ hc0 hω y hy)
  · intro z
    rw [QuadExt.cnt_eq, QuadExt.cnt_nzL]
    by_cases e : z = (Cubic.cubic (ring (2 * r + 1 + 1)) c).zero
    · rw [ite_pos' _ _ e, ite_pos' _ _ e]
    · rw [ite_neg' _ _ e, ite_neg' _ _ e, hc]
  · intro z hz e
    rw [QuadExt.cnt_eq, QuadExt.cnt_nzL, ite_pos' _ _ e] at hz
    exact Nat.lt_irrefl 0 hz
  · exact fun e => PowerSum.one_ne_zero' (2 * r + 1) (congrArg Prod.fst e)
  · exact hx

/-- **𝔽_{p³} as a finite field of the interface.** -/
def ffc (hpr : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = (2 * r + 1 + 1 + 1)) (hJ : 2 * r + 1 + 1 = 3 * m) (hc0 : c ≠ (ring (2 * r + 1 + 1)).zero) (hω : (Frobenius.pw (ring (2 * r + 1 + 1)) c m) ≠ (ring (2 * r + 1 + 1)).one) : FinField.FF (Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1) × Zp (2 * r + 1 + 1)) :=
  MkFF.mkFF (Cubic.cubic (ring (2 * r + 1 + 1)) c) (CubicField.nozd3 (2 * r + 1) c m hpr hJ hc0 hω) (prodL (prodL (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1)) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (CMInert.allZ (2 * r + 1 + 1) (2 * r + 1 + 1 + 1))) (compT r) (4 * r * r * r + 18 * r * r + 27 * r + 12)
    (cardT r) (fun e => GaussSplit.one_ne_negone (2 * r) (congrArg Prod.fst e).symm) (fermatC r c m hpr hJ hc0 hω)

end Inst

end CubicInst

#print axioms CubicInst.prodL
#print axioms CubicInst.sum_prodL
#print axioms CubicInst.delta_prod
#print axioms CubicInst.comp_prodL
#print axioms CubicInst.card_prodL
#print axioms CubicInst.cube_form
#print axioms CubicInst.compT
#print axioms CubicInst.cardT
#print axioms CubicInst.ivC
#print axioms CubicInst.fermatC
#print axioms CubicInst.ffc
