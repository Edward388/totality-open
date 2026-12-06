/-
  lang/Mult11 — T51: **the coefficients of η(2z)η(22z) are multiplicative**. With C(k) = [q^k] η(2z)η(22z)
  (= All11w.c11 (k − 1) (2k)) and the cubic character w11 : ℤ[θ] → ℤ[ζ₃] (Chi11):
    C(k) = Σ_(α primary, N α = k) w11(α)   (first coordinate; the ζ-coordinate vanishes)    for 11 ∤ k,
  so HeckeMult11G.hecke_mult11 gives C(mn) = C(m)C(n) for coprime m, n prime to 11.
    fst_sum, snd_sum, pr, mul_I, cw_fst, cw_snd, even_w, pm_one, all_prim, w2_cj, pr_cj, conj_zero, w_sg, coef_eq, mult11
  Steps: Theta11A.theta11 (8C = Σ_(N z = k) (2 sg b − sg a − sg a sg b) = Σ 2(2w₁ − w₂)); exactly one of ±α is primary
  (Prim11.normalize11, unit_one11), so the full sum is twice the primary sum; conjugation keeps primality (prim11_cj)
  and negates w₂, so Σ_primary w₂ = 0.
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.Chi11
import W1.lang.HeckeMult11G
import W1.lib.RingTac
import W1.lib.IntRing

namespace Mult11

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg)
open Inv11 (E E_pos E_neg)
open Chi11 (w11 w11_eq sg_pm)

abbrev Z := LibInt.intR
abbrev W := Cyclo3.cyc3 LibInt.intR
abbrev R11 := Ring11.ring11 LibInt.intR

theorem fst_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, (sumK W f l).1 = sumK Z (fun a => (f a).1) l
  | [] => rfl
  | a :: l => by
    show (f a).1 + (sumK W f l).1 = (f a).1 + sumK Z (fun a => (f a).1) l
    rw [fst_sum f l]

theorem snd_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, (sumK W f l).2 = sumK Z (fun a => (f a).2) l
  | [] => rfl
  | a :: l => by
    show (f a).2 + (sumK W f l).2 = (f a).2 + sumK Z (fun a => (f a).2) l
    rw [snd_sum f l]

/-- the primary indicator. -/
def pr (z : Int × Int) : Int := if Prim11.Prim11 z then 1 else 0

theorem mul_I (k : Nat) (z x : Int × Int) :
    W.mul (HeckeMult11G.I11 W k z) x = (E k z * pr z * x.1, E k z * pr z * x.2) := by
  by_cases hP : HeckeMult11.PD11 k z
  · rw [HeckeMult11G.I11_pos W _ _ hP]
    have he : E k z = 1 := E_pos k z hP.1
    have hp : pr z = 1 := ite_pos' _ _ hP.2
    rw [he, hp]
    exact Prod.ext (by show 1 * x.1 + -(0 * x.2) = 1 * 1 * x.1; lib_int)
      (by show 1 * x.2 + 0 * x.1 + -(0 * x.2) = 1 * 1 * x.2; lib_int)
  · rw [HeckeMult11G.I11_neg W _ _ hP]
    have h0 : E k z * pr z = 0 := by
      by_cases he : Euc11.en z = Int.ofNat k
      · have hp : pr z = 0 := ite_neg' _ _ (fun hp => hP ⟨he, hp⟩)
        rw [hp]; lib_int
      · rw [E_neg k z he]; show 0 * pr z = 0; lib_int
    rw [h0]
    exact Prod.ext (by show 0 * x.1 + -(0 * x.2) = 0 * x.1; lib_int)
      (by show 0 * x.2 + 0 * x.1 + -(0 * x.2) = 0 * x.2; lib_int)

theorem cw_fst (k : Nat) :
    (HeckeMult11G.cw11 W w11 k).1 = sumK Z (fun z => E k z * (pr z * (w11 z).1)) (box (12 * k)) := by
  unfold HeckeMult11G.cw11
  rw [fst_sum]
  exact sumK_ext Z _ _ (fun z => by rw [mul_I]; show E k z * pr z * (w11 z).1 = _; lib_int) _

theorem cw_snd (k : Nat) :
    (HeckeMult11G.cw11 W w11 k).2 = sumK Z (fun z => E k z * (pr z * (w11 z).2)) (box (12 * k)) := by
  unfold HeckeMult11G.cw11
  rw [snd_sum]
  exact sumK_ext Z _ _ (fun z => by rw [mul_I]; show E k z * pr z * (w11 z).2 = _; lib_int) _

theorem even_w (z : Int × Int) : w11 (Sel11C.sig z) = w11 z := by
  unfold w11
  show Chi11.tbl (sg (-z.1)) (sg (-z.2)) = Chi11.tbl (sg z.1) (sg z.2)
  rw [Sel11B.sg_neg, Sel11B.sg_neg]

/-- **exactly one of ±z is primary** (11 ∤ N z). -/
theorem pm_one (z : Int × Int) (h11 : ∀ j, Euc11.en z ≠ 11 * j) : pr z + pr (Sel11C.sig z) = 1 := by
  obtain ⟨u, hu, hp⟩ := Prim11.normalize11 z h11
  rcases Prim11.unit_pm11 u hu with e | e
  · rw [e] at hp
    have hz : Prim11.Prim11 z := (R11.one_mul z) ▸ hp
    have hn : ¬ Prim11.Prim11 (Sel11C.sig z) := fun hs => by
      have h1 := Prim11.unit_one11 (-1, 0) z rfl hz (by rw [Prim11.neg_mul11]; exact hs)
      exact Chi11.mne (congrArg Prod.fst h1)
    unfold pr; rw [ite_pos' _ _ hz, ite_neg' _ _ hn] <;> rfl
  · rw [e, Prim11.neg_mul11] at hp
    have hp' : Prim11.Prim11 (Sel11C.sig z) := hp
    have hn : ¬ Prim11.Prim11 z := fun hz => by
      have h1 := Prim11.unit_one11 (-1, 0) z rfl hz (by rw [Prim11.neg_mul11]; exact hp)
      exact Chi11.mne (congrArg Prod.fst h1)
    unfold pr; rw [ite_neg' _ _ hn, ite_pos' _ _ hp'] <;> rfl

/-- **the full level-set sum of an even weight is twice the primary sum.** -/
theorem all_prim (k : Nat) (hk : ∀ j, Int.ofNat k ≠ 11 * j) (f : Int × Int → Int) (hf : ∀ z, f (Sel11C.sig z) = f z) :
    sumK Z (fun z => E k z * f z) (box (12 * k)) = 2 * sumK Z (fun z => E k z * (pr z * f z)) (box (12 * k)) := by
  have p1 : ∀ z, E k z * f z = Z.add (E k z * (pr z * f z)) (E k z * (pr (Sel11C.sig z) * f z)) := fun z => by
    by_cases he : Euc11.en z = Int.ofNat k
    · have h1 := pm_one z (fun j ej => hk j (he.symm.trans ej))
      show E k z * f z = E k z * (pr z * f z) + E k z * (pr (Sel11C.sig z) * f z)
      calc E k z * f z = E k z * ((pr z + pr (Sel11C.sig z)) * f z) := by rw [h1]; lib_int
        _ = _ := by lib_int
    · rw [E_neg k z he]; show 0 * f z = 0 * (pr z * f z) + 0 * (pr (Sel11C.sig z) * f z); lib_int
  rw [sumK_ext Z _ _ p1, sumK_add]
  have p2 := Inv11.inv_sum k (12 * k) (Nat.le_refl _) Sel11C.sig Sel11C.sig_inv Sel11C.sig_en (fun z => pr z * f z)
  have p2' : sumK Z (fun z => E k z * (pr (Sel11C.sig z) * f z)) (box (12 * k)) = sumK Z (fun z => E k z * (pr z * f z)) (box (12 * k)) :=
    (sumK_ext Z (fun z => E k z * (pr (Sel11C.sig z) * f z)) (fun z => Z.mul (E k z) (pr (Sel11C.sig z) * f (Sel11C.sig z)))
      (fun z => by rw [hf] <;> rfl) _).trans p2
  rw [p2']
  show _ + _ = (2 : Int) * _
  lib_int

theorem w2_cj (z : Int × Int) : (w11 (Euc11.cj z)).2 = -(w11 z).2 := by
  have e1 : sg (Euc11.cj z).1 = sg z.1 * sg z.2 := Theta11A.sg_add z.1 z.2
  have e2 : sg (Euc11.cj z).2 = sg z.2 := Sel11B.sg_neg z.2
  rw [w11_eq _ _ _ e1 e2]
  rcases sg_pm z.1 with ha | ha <;> rcases sg_pm z.2 with hb | hb <;>
    rw [w11_eq z _ _ ha hb, ha, hb] <;> rfl

theorem pr_cj (z : Int × Int) : pr (Euc11.cj z) = pr z := by
  unfold pr
  by_cases hz : Prim11.Prim11 z
  · rw [ite_pos' _ _ hz, ite_pos' _ _ (Prim11.prim11_cj z hz)]
  · have hn : ¬ Prim11.Prim11 (Euc11.cj z) := fun hc => hz (by
      have h2 := Prim11.prim11_cj _ hc
      rw [show Euc11.cj (Euc11.cj z) = z from Theta11A.cj_inv z] at h2
      exact h2)
    rw [ite_neg' _ _ hz, ite_neg' _ _ hn]

/-- **the ζ-coordinate vanishes**: Σ_(primary, N z = k) w₂ = 0. -/
theorem conj_zero (k : Nat) : sumK Z (fun z => E k z * (pr z * (w11 z).2)) (box (12 * k)) = 0 := by
  have hi := Inv11.inv_sum k (12 * k) (Nat.le_refl _) Euc11.cj (fun z => Theta11A.cj_inv z) (fun z => Theta11A.cj_en z)
    (fun z => pr z * (w11 z).2)
  rw [sumK_ext Z (fun z => Z.mul (E k z) (pr (Euc11.cj z) * (w11 (Euc11.cj z)).2)) (fun z => Z.neg (Z.mul (E k z) (pr z * (w11 z).2)))
    (fun z => by rw [pr_cj, w2_cj]; show E k z * (pr z * -(w11 z).2) = -(E k z * (pr z * (w11 z).2)); lib_int),
    All27w.sumK_neg] at hi
  have h2 : sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k)) = 0 := by
    apply All27w.two_cancel
    calc 2 * sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k))
        = sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k)) - Z.neg (sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k))) := by
          show _ = _ - -_; lib_int
      _ = 0 := by
          rw [hi]
          show sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k)) - sumK Z (fun z => Z.mul (E k z) (pr z * (w11 z).2)) (box (12 * k)) = 0
          lib_int
  exact h2

theorem w_sg (z : Int × Int) : 2 * sg z.2 - sg z.1 - sg z.1 * sg z.2 = 2 * (2 * (w11 z).1 - (w11 z).2) := by
  rcases sg_pm z.1 with ha | ha <;> rcases sg_pm z.2 with hb | hb <;>
    rw [w11_eq z _ _ ha hb, ha, hb] <;> rfl

theorem eight (x : Int) (h : 8 * x = 0) : x = 0 :=
  All27w.two_cancel _ (All27w.two_cancel _ (All27w.two_cancel _ (by
    calc 2 * (2 * (2 * x)) = 8 * x := by lib_int
      _ = 0 := h)))

/-- **C(k) is the primary character sum**, and the ζ-part vanishes. -/
theorem coef_eq (m : Nat) (h11 : ∀ j, Int.ofNat (m + 1) ≠ 11 * j) :
    All11w.c11 m (2 * (m + 1)) = (HeckeMult11G.cw11 W w11 (m + 1)).1 ∧ (HeckeMult11G.cw11 W w11 (m + 1)).2 = 0 := by
  have hz := conj_zero (m + 1)
  refine ⟨?_, (cw_snd (m + 1)).trans hz⟩
  have ht := Theta11A.theta11 m
  rw [sumK_ext Z (fun z => Z.mul (E (m + 1) z) (2 * sg z.2 - sg z.1 - sg z.1 * sg z.2))
      (fun z => E (m + 1) z * (2 * (2 * (w11 z).1 - (w11 z).2))) (fun z => by rw [w_sg] <;> rfl),
    all_prim (m + 1) h11 (fun z => 2 * (2 * (w11 z).1 - (w11 z).2)) (fun z => by rw [even_w])] at ht
  have hs : sumK Z (fun z => E (m + 1) z * (pr z * (2 * (2 * (w11 z).1 - (w11 z).2)))) (box (12 * (m + 1)))
      = Z.add (Z.mul 4 (sumK Z (fun z => E (m + 1) z * (pr z * (w11 z).1)) (box (12 * (m + 1)))))
          (Z.neg (Z.mul 2 (sumK Z (fun z => E (m + 1) z * (pr z * (w11 z).2)) (box (12 * (m + 1)))))) := by
    rw [sumK_ext Z (fun z => E (m + 1) z * (pr z * (2 * (2 * (w11 z).1 - (w11 z).2))))
        (fun z => Z.add (Z.mul 4 (E (m + 1) z * (pr z * (w11 z).1))) (Z.neg (Z.mul 2 (E (m + 1) z * (pr z * (w11 z).2)))))
        (fun z => by show _ = (4 : Int) * _ + -((2 : Int) * _); lib_int),
      sumK_add, All27w.sumK_neg, ← mul_sumK Z 4 (fun z => E (m + 1) z * (pr z * (w11 z).1)),
      ← mul_sumK Z 2 (fun z => E (m + 1) z * (pr z * (w11 z).2))]
  rw [hs, hz, ← cw_fst (m + 1)] at ht
  have h8 : 8 * (All11w.c11 m (2 * (m + 1)) - (HeckeMult11G.cw11 W w11 (m + 1)).1) = 0 := by
    calc 8 * (All11w.c11 m (2 * (m + 1)) - (HeckeMult11G.cw11 W w11 (m + 1)).1)
        = 8 * All11w.c11 m (2 * (m + 1)) - 8 * (HeckeMult11G.cw11 W w11 (m + 1)).1 := by lib_int
      _ = 2 * (4 * (HeckeMult11G.cw11 W w11 (m + 1)).1 + -(2 * 0)) - 8 * (HeckeMult11G.cw11 W w11 (m + 1)).1 := by rw [ht] <;> rfl
      _ = 0 := by lib_int
  have h0 := eight _ h8
  calc All11w.c11 m (2 * (m + 1)) = (All11w.c11 m (2 * (m + 1)) - (HeckeMult11G.cw11 W w11 (m + 1)).1) + (HeckeMult11G.cw11 W w11 (m + 1)).1 := by lib_int
    _ = _ := by rw [h0]; lib_int

/-- **11a weight one: C(mn) = C(m)·C(n)** for coprime m, n prime to 11 (C(k) = [q^k] η(2z)η(22z)). -/
theorem mult11 (m n p : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (hm : ∀ j, Int.ofNat (m + 1) ≠ 11 * j) (hn : ∀ j, Int.ofNat (n + 1) ≠ 11 * j)
    (hp : (m + 1) * (n + 1) = p + 1) (hp11 : ∀ j, Int.ofNat (p + 1) ≠ 11 * j) :
    All11w.c11 p (2 * (p + 1)) = All11w.c11 m (2 * (m + 1)) * All11w.c11 n (2 * (n + 1)) := by
  have hh := HeckeMult11G.hecke_mult11 W w11 Chi11.w11_mul m n s t hst hm hn
  rw [hp] at hh
  obtain ⟨cp, _⟩ := coef_eq p hp11
  obtain ⟨cm, sm⟩ := coef_eq m hm
  obtain ⟨cn, sn⟩ := coef_eq n hn
  rw [cp, cm, cn, hh]
  show (HeckeMult11G.cw11 W w11 (m + 1)).1 * (HeckeMult11G.cw11 W w11 (n + 1)).1 + -((HeckeMult11G.cw11 W w11 (m + 1)).2 * (HeckeMult11G.cw11 W w11 (n + 1)).2) = _
  rw [sm, sn]
  lib_int

end Mult11

#print axioms Mult11.fst_sum
#print axioms Mult11.snd_sum
#print axioms Mult11.pr
#print axioms Mult11.mul_I
#print axioms Mult11.cw_fst
#print axioms Mult11.cw_snd
#print axioms Mult11.even_w
#print axioms Mult11.pm_one
#print axioms Mult11.all_prim
#print axioms Mult11.w2_cj
#print axioms Mult11.pr_cj
#print axioms Mult11.conj_zero
#print axioms Mult11.w_sg
#print axioms Mult11.eight
#print axioms Mult11.coef_eq
#print axioms Mult11.mult11
