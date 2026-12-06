/-
  lang/FinSign — T43, cycle 73: the mod-8 count Σ_x χ(x³ − x) = 3 − q + 4 I(i) + 8 H₂ over any finite field containing
  i (i² = −1), ordered by an injective key — port of SignCM/SignCM2 to FinField.FF.

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.FinPairing
import W1.lang.Thue
import W1.lang.CMInert

namespace FinSign

open YMChain FiniteRecChain FinField FinConic FinMoment

variable {R : Type} [DecidableEq R] (F : FF R) (key : R → Nat)

def f (x : R) : R := CMInert.cub F.K x

def I (x : R) : Int := if chi F (f F x) = 1 then 1 else 0

def H : Int := sumK Z (fun x => FinPairing.ltI key x (F.K.neg x) * I F x) F.els

theorem chi_f_split (x : R) :
    chi F (f F x) = 2 * I F x + -1 + delta Z (f F x) F.K.zero := by
  unfold I
  by_cases h0 : f F x = F.K.zero
  · rw [h0, chi_zero, FinMoment.delta_one _ _ rfl, ite_neg' _ _ (fun e => FinClass.z01 e)]; rfl
  · rw [FinMoment.delta_zero _ _ h0]
    cases FinClass.chi_cases F (f F x) with
    | inl h => exact absurd h (FinClass.chi_ne_zero F _ h0)
    | inr h =>
      cases h with
      | inl h1 => rw [h1, ite_pos' _ _ rfl]; rfl
      | inr h1 => rw [h1, ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl

theorem f_neg (x : R) : f F (F.K.neg x) = F.K.neg (f F x) := by
  unfold f; show F.K.add (F.K.mul (F.K.mul (F.K.neg x) (F.K.neg x)) (F.K.neg x)) (F.K.neg (F.K.neg x))
    = F.K.neg (F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x)); lib_ring

theorem I_neg (hm1 : chi F (F.K.neg F.K.one) = 1) (x : R) : I F (F.K.neg x) = I F x := by
  unfold I
  have : chi F (f F (F.K.neg x)) = chi F (f F x) := by
    rw [f_neg, show F.K.neg (f F x) = F.K.mul (F.K.neg F.K.one) (f F x) by lib_ring, chi_mul F, hm1]; lib_int
  rw [this]

theorem f_zero_iff (x : R)
    (h : f F x = F.K.zero) : x = F.K.zero ∨ x = F.K.one ∨ x = F.K.neg F.K.one := by
  have e : f F x = F.K.mul x (F.K.mul (F.K.add x (F.K.neg F.K.one)) (F.K.add x F.K.one)) := by
    unfold f; show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = _; lib_ring
  rw [e] at h
  cases F.nozd _ _ h with
  | inl h0 => exact Or.inl h0
  | inr h1 =>
    cases F.nozd _ _ h1 with
    | inl h2 => exact Or.inr (Or.inl (FinMoment.eq_of_sub_zero F _ _ h2))
    | inr h2 =>
      right; right
      exact DetChain.neg_unique F.K _ _ h2

theorem I_zero : I F F.K.zero = 0 := by
  unfold I
  have : f F F.K.zero = F.K.zero := by unfold f; show F.K.add (F.K.mul (F.K.mul F.K.zero F.K.zero) F.K.zero) (F.K.neg F.K.zero) = _; lib_ring
  rw [this, chi_zero, ite_neg' _ _ (fun e => FinClass.z01 e)]

theorem roots_f :
    sumK Z (fun x => delta Z (f F x) F.K.zero) F.els = 3 := by
  have n01 : F.K.zero ≠ F.K.one := fun e => FinConic.one_ne_zero F e.symm
  have n0m : F.K.zero ≠ F.K.neg F.K.one := fun e => n01 (by
    have := congrArg F.K.neg e; rw [DetChain.neg_neg'] at this
    rw [← this]; exact (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)))
  have n1m : F.K.one ≠ F.K.neg F.K.one := fun e => F.ne_pm e.symm
  have pt : ∀ x, delta Z (f F x) F.K.zero = Z.add (delta Z x F.K.zero) (Z.add (delta Z x F.K.one) (delta Z x (F.K.neg F.K.one))) :=
    fun x => by
      by_cases h : f F x = F.K.zero
      · rw [FinMoment.delta_one _ _ h]
        cases f_zero_iff F x h with
        | inl h0 => rw [h0, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ n01, FinMoment.delta_zero _ _ n0m]; rfl
        | inr h1 =>
          cases h1 with
          | inl h1 => rw [h1, FinMoment.delta_zero _ _ (fun e => n01 e.symm), FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ n1m]; rfl
          | inr h1 => rw [h1, FinMoment.delta_zero _ _ (fun e => n0m e.symm), FinMoment.delta_zero _ _ (fun e => n1m e.symm),
              FinMoment.delta_one _ _ rfl]; rfl
      · have hfx : ∀ c, x = c → f F c = F.K.zero → False := fun c e hc => h (e ▸ hc)
        have f0 : f F F.K.zero = F.K.zero := by unfold f; show F.K.add (F.K.mul (F.K.mul F.K.zero F.K.zero) F.K.zero) (F.K.neg F.K.zero) = _; lib_ring
        have f1 : f F F.K.one = F.K.zero := by unfold f; show F.K.add (F.K.mul (F.K.mul F.K.one F.K.one) F.K.one) (F.K.neg F.K.one) = _; lib_ring
        have fm : f F (F.K.neg F.K.one) = F.K.zero := by
          unfold f; show F.K.add (F.K.mul (F.K.mul (F.K.neg F.K.one) (F.K.neg F.K.one)) (F.K.neg F.K.one)) (F.K.neg (F.K.neg F.K.one)) = _; lib_ring
        rw [FinMoment.delta_zero _ _ h, FinMoment.delta_zero _ _ (fun e => hfx _ e f0), FinMoment.delta_zero _ _ (fun e => hfx _ e f1),
          FinMoment.delta_zero _ _ (fun e => hfx _ e fm)]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, show sumK Z (fun x => delta Z x F.K.zero) F.els = 1 from F.comp F.K.zero,
    show sumK Z (fun x => delta Z x F.K.one) F.els = 1 from F.comp F.K.one,
    show sumK Z (fun x => delta Z x (F.K.neg F.K.one)) F.els = 1 from F.comp _]
  rfl

theorem sum_I (hkey : ∀ x y, key x = key y → x = y) (hm1 : chi F (F.K.neg F.K.one) = 1) : sumK Z (I F) F.els = 2 * H F key := by
  rw [FinPairing.pairing key hkey F.K.neg (DetChain.neg_neg' F.K) (I F) (I_neg F hm1) F.els (F.comp)]
  have pt : ∀ x, FinPairing.eqI (F.K.neg x) x * I F x = 0 := fun x => by
    unfold FinPairing.eqI
    by_cases h : F.K.neg x = x
    · have hx : x = F.K.zero := by
        by_cases hx : x = F.K.zero
        · exact hx
        · exact absurd h.symm (FinMoment.two_ne F x hx)
      rw [hx, I_zero]; lib_int
    · rw [ite_neg' _ _ h]; lib_int
  rw [sumK_ext Z _ (fun _ => (0 : Int)) pt, zsum]
  show 0 + 2 * H F key = 2 * H F key
  lib_int

/-- **Σ_x χ(x³ − x) = 4H − p + 3.** -/
theorem S_eq (hkey : ∀ x y, key x = key y → x = y) (hm1 : chi F (F.K.neg F.K.one) = 1) : sumK Z (fun x => chi F (f F x)) F.els = 4 * H F key + -1 * PP F + 3 := by
  have pt : ∀ x, chi F (f F x) = Z.add (Z.add (Z.mul 2 (I F x)) (-1)) (delta Z (f F x) F.K.zero) := fun x => by
    rw [chi_f_split]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, ← mul_sumK, sum_I F key hkey hm1, roots_f F]
  have : sumK Z (fun _ => (-1 : Int)) F.els = -1 * PP F := by
    rw [← FinMoment.sum_one F]
    show _ = Z.mul (-1) (sumK Z (fun _ => (1 : Int)) F.els)
    rw [mul_sumK]; rfl
  rw [this]
  show 2 * (2 * H F key) + -1 * PP F + 3 = _
  lib_int



abbrev half (x : R) : Prop := key x < key (F.K.neg x)

theorem iv_neg_one : F.iv (F.K.neg F.K.one) = F.K.neg F.K.one := by
  have h0 : F.K.neg F.K.one ≠ F.K.zero := fun e => FinConic.one_ne_zero F (by
    rw [← DetChain.neg_neg' F.K F.K.one, e]; exact (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)).symm)
  have h1 := F.iv_mul _ h0
  have h2 : F.K.mul (F.K.neg F.K.one) (F.K.neg F.K.one) = F.K.one := by lib_ring
  calc F.iv (F.K.neg F.K.one) = F.K.mul (F.iv (F.K.neg F.K.one)) (F.K.mul (F.K.neg F.K.one) (F.K.neg F.K.one)) := by rw [h2]; lib_ring
    _ = F.K.mul (F.K.mul (F.iv (F.K.neg F.K.one)) (F.K.neg F.K.one)) (F.K.neg F.K.one) := by lib_ring
    _ = F.K.neg F.K.one := by rw [h1]; lib_ring

theorem iv_neg (x : R) : F.iv (F.K.neg x) = F.K.neg (F.iv x) := by
  rw [show F.K.neg x = F.K.mul (F.K.neg F.K.one) x by lib_ring, F.iv_hom, iv_neg_one F]
  lib_ring

theorem I_inv (hm1 : chi F (F.K.neg F.K.one) = 1) (x : R) (hx : x ≠ F.K.zero) : I F (F.iv x) = I F x := by
  unfold I
  have hxy : F.K.mul x (F.iv x) = F.K.one := by rw [F.K.mul_comm]; exact F.iv_mul x hx
  have hy0 : F.iv x ≠ F.K.zero := fun e => by rw [e, DetChain.mul_zero] at hxy; exact FinConic.one_ne_zero F hxy.symm
  have e : f F (F.iv x) = F.K.mul (F.K.mul (F.K.mul (F.iv x) (F.iv x)) (F.K.mul (F.iv x) (F.iv x))) (F.K.mul (F.K.neg F.K.one) (f F x)) := by
    have id : f F (F.iv x) = F.K.add (F.K.mul (F.K.mul (F.K.mul (F.iv x) (F.iv x)) (F.K.mul (F.iv x) (F.iv x))) (F.K.mul (F.K.neg F.K.one) (f F x)))
        (F.K.add (F.K.mul (F.K.mul (F.K.mul (F.iv x) (F.iv x)) (F.iv x)) (F.K.add F.K.one (F.K.neg (F.K.mul x (F.iv x)))))
          (F.K.neg (F.K.mul (F.iv x) (F.K.add F.K.one (F.K.neg (F.K.mul (F.K.mul x (F.iv x)) (F.K.mul (F.K.mul x (F.iv x)) (F.K.mul x (F.iv x))))))))) := by
      unfold f; show F.K.add (F.K.mul (F.K.mul (F.iv x) (F.iv x)) (F.iv x)) (F.K.neg (F.iv x)) = _
      show _ = F.K.add _ (F.K.add _ (F.K.neg (F.K.mul (F.iv x) (F.K.add F.K.one (F.K.neg (F.K.mul (F.K.mul x (F.iv x))
        (F.K.mul (F.K.mul x (F.iv x)) (F.K.mul x (F.iv x))))))))) 
      unfold CMInert.cub
      lib_ring
    rw [id, hxy, F.K.add_neg, F.K.one_mul, F.K.one_mul, F.K.add_neg, DetChain.mul_zero, DetChain.mul_zero]
    have : F.K.neg F.K.zero = F.K.zero := (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)).symm
    rw [this, DetChain.add_zero', DetChain.add_zero']
  have hc : chi F (f F (F.iv x)) = chi F (f F x) := by
    rw [e, chi_mul F, chi_mul F, chi_sq F _ hy0, chi_mul F, hm1]
    lib_int
  rw [hc]

theorem neg_neg (x : R) : F.K.neg (F.K.neg x) = x := DetChain.neg_neg' F.K x

theorem half_or (hkey : ∀ x y, key x = key y → x = y) (x : R)
    (hx : x ≠ F.K.zero) : half F key x ∨ half F key (F.K.neg x) := by
  unfold half
  rw [neg_neg]
  cases Nat.lt_or_ge (key x) (key (F.K.neg x)) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (Nat.lt_of_le_of_ne h (fun e => FinMoment.two_ne F x hx (hkey _ _ e.symm)))

theorem half_not_both (x : R) (h1 : half F key x) (h2 : half F key (F.K.neg x)) : False := by
  unfold half at h1 h2
  rw [neg_neg] at h2
  exact Nat.lt_irrefl _ (Nat.lt_trans h1 h2)

def r (x : R) : R := if half F key (F.iv x) then F.iv x else F.K.neg (F.iv x)

theorem iv_ne_zero (x : R)
    (hx : x ≠ F.K.zero) : F.iv x ≠ F.K.zero := fun e => by
  have := F.iv_mul x hx
  rw [e, DetChain.zero_mul'] at this
  exact FinConic.one_ne_zero F this.symm

theorem r_half (hkey : ∀ x y, key x = key y → x = y) (x : R)
    (hx : x ≠ F.K.zero) : half F key (r F key x) := by
  unfold r
  by_cases h : half F key (F.iv x)
  · rw [ite_pos' _ _ h]; exact h
  · rw [ite_neg' _ _ h]
    cases half_or F key hkey (F.iv x) (FinConic.iv_ne_zero F x hx) with
    | inl h' => exact absurd h' h
    | inr h' => exact h'

theorem r_ne_zero (x : R)
    (hx : x ≠ F.K.zero) : r F key x ≠ F.K.zero := by
  unfold r
  by_cases h : half F key (F.iv x)
  · rw [ite_pos' _ _ h]; exact FinConic.iv_ne_zero F x hx
  · rw [ite_neg' _ _ h]
    intro e
    apply FinConic.iv_ne_zero F x hx
    rw [← neg_neg F (F.iv x), e]
    exact (DetChain.neg_unique F.K _ _ (F.K.zero_add F.K.zero)).symm

theorem iv_r (x : R) :
    F.iv (r F key x) = x ∨ F.iv (r F key x) = F.K.neg x := by
  unfold r
  by_cases h : half F key (F.iv x)
  · rw [ite_pos' _ _ h, FinConic.inv_inv F]; exact Or.inl rfl
  · rw [ite_neg' _ _ h, iv_neg, FinConic.inv_inv F]; exact Or.inr rfl

theorem r_r (x : R)
    (hhx : half F key x) : r F key (r F key x) = x := by
  show (if half F key (F.iv (r F key x)) then F.iv (r F key x) else F.K.neg (F.iv (r F key x))) = x
  cases iv_r F key x with
  | inl e => rw [e, ite_pos' _ _ hhx]
  | inr e =>
    rw [e, ite_neg' _ _ (fun h => half_not_both F key x hhx h), neg_neg]

def rho (x : R) : R := if (x ≠ F.K.zero ∧ half F key x) then r F key x else x

theorem rho_invol (hkey : ∀ x y, key x = key y → x = y) (x : R) :
    rho F key (rho F key x) = x := by
  by_cases h : x ≠ F.K.zero ∧ half F key x
  · have e1 : rho F key x = r F key x := ite_pos' _ _ h
    have h' : r F key x ≠ F.K.zero ∧ half F key (r F key x) := ⟨r_ne_zero F key x h.1, r_half F key hkey x h.1⟩
    rw [e1]
    show (if (r F key x ≠ F.K.zero ∧ half F key (r F key x)) then r F key (r F key x) else r F key x) = x
    rw [ite_pos' _ _ h', r_r F key x h.2]
  · have e1 : rho F key x = x := ite_neg' _ _ h
    rw [e1, e1]

def J (x : R) : Int := FinPairing.ltI key x (F.K.neg x) * I F x

theorem ltI_half (x : R) (h : half F key x) : FinPairing.ltI key x (F.K.neg x) = 1 := ite_pos' _ _ h
theorem ltI_nhalf (x : R) (h : ¬ half F key x) : FinPairing.ltI key x (F.K.neg x) = 0 := ite_neg' _ _ h

theorem I_r (hm1 : chi F (F.K.neg F.K.one) = 1)
    (x : R) (hx : x ≠ F.K.zero) : I F (r F key x) = I F x := by
  unfold r
  by_cases h : half F key (F.iv x)
  · rw [ite_pos' _ _ h]; exact I_inv F hm1 x hx
  · rw [ite_neg' _ _ h, I_neg F hm1]; exact I_inv F hm1 x hx

theorem J_rho (hkey : ∀ x y, key x = key y → x = y) (hm1 : chi F (F.K.neg F.K.one) = 1)
    (x : R) : J F key (rho F key x) = J F key x := by
  by_cases h : x ≠ F.K.zero ∧ half F key x
  · have e1 : rho F key x = r F key x := ite_pos' _ _ h
    rw [e1]
    unfold J
    rw [ltI_half F key _ (r_half F key hkey x h.1), ltI_half F key _ h.2, I_r F key hm1 x h.1]
  · have e1 : rho F key x = x := ite_neg' _ _ h
    rw [e1]

theorem iv_unique (y z : R)
    (hy : y ≠ F.K.zero) (h : F.K.mul y z = F.K.one) : F.iv y = z := by
  have := F.iv_mul y hy
  calc F.iv y = F.K.mul (F.iv y) (F.K.mul y z) := by rw [h, F.K.mul_comm, F.K.one_mul]
    _ = F.K.mul (F.K.mul (F.iv y) y) z := by lib_ring
    _ = z := by rw [this, F.K.one_mul]

theorem sq_roots (i x : R)
    (hi : F.K.mul i i = F.K.neg F.K.one) (hx : F.K.mul x x = F.K.neg F.K.one) : x = i ∨ x = F.K.neg i := by
  have e : F.K.mul (F.K.add x (F.K.neg i)) (F.K.add x i) = F.K.add (F.K.mul x x) (F.K.neg (F.K.mul i i)) := by lib_ring
  rw [hx, hi, F.K.add_neg] at e
  cases F.nozd _ _ e with
  | inl h => exact Or.inl (FinMoment.eq_of_sub_zero F _ _ h)
  | inr h => exact Or.inr (DetChain.neg_unique F.K _ _ h)

theorem I_pm_one (x : R)
    (hx : F.K.mul x x = F.K.one) : I F x = 0 := by
  have hf : f F x = F.K.zero := by
    have : f F x = F.K.mul x (F.K.add (F.K.mul x x) (F.K.neg F.K.one)) := by
      unfold f; show F.K.add (F.K.mul (F.K.mul x x) x) (F.K.neg x) = _; lib_ring
    rw [this, hx, F.K.add_neg, DetChain.mul_zero]
  unfold I
  rw [hf, chi_zero, ite_neg' _ _ (fun e => FinClass.z01 e)]

theorem i_ne_zero (i : R) (hi : F.K.mul i i = F.K.neg F.K.one) : i ≠ F.K.zero := fun e => by
  rw [e, DetChain.zero_mul'] at hi
  apply FinConic.one_ne_zero F
  have := congrArg (fun z => F.K.add z F.K.one) hi
  exact (F.K.zero_add F.K.one).symm.trans (this.trans (DetChain.add_neg' F.K F.K.one))

theorem fixed_pt (i : R)
    (hi : F.K.mul i i = F.K.neg F.K.one) (x : R) :
    FinPairing.eqI (rho F key x) x * J F key x = delta Z x i * J F key x + delta Z x (F.K.neg i) * J F key x := by
  have hi0 := i_ne_zero F i hi
  by_cases h : x ≠ F.K.zero ∧ half F key x
  · have e1 : rho F key x = r F key x := ite_pos' _ _ h
    have hJ : J F key x = I F x := by unfold J; rw [ltI_half F key x h.2]; lib_int
    rw [e1, hJ]
    by_cases hx2 : F.K.mul x x = F.K.neg F.K.one
    · have hivx : F.iv x = F.K.neg x := iv_unique F x _ h.1 (by
        have : F.K.mul x (F.K.neg x) = F.K.neg (F.K.mul x x) := by lib_ring
        rw [this, hx2, neg_neg])
      have hrx : r F key x = x := by
        unfold r
        rw [hivx, ite_neg' _ _ (fun hh => half_not_both F key x h.2 hh), neg_neg]
      have hq : FinPairing.eqI (r F key x) x = 1 := by unfold FinPairing.eqI; rw [ite_pos' _ _ hrx]
      rw [hq]
      have hin : i ≠ F.K.neg i := FinMoment.two_ne F i hi0
      cases sq_roots F i x hi hx2 with
      | inl e => rw [e, FinMoment.delta_one _ _ rfl, FinMoment.delta_zero _ _ hin]; lib_int
      | inr e => rw [e, FinMoment.delta_zero _ _ (fun e' => hin e'.symm), FinMoment.delta_one _ _ rfl]; lib_int
    · have hxi : x ≠ i := fun e => hx2 (by rw [e]; exact hi)
      have hxi' : x ≠ F.K.neg i := fun e => hx2 (by rw [e, Thue.negsq F.K]; exact hi)
      rw [FinMoment.delta_zero _ _ hxi, FinMoment.delta_zero _ _ hxi']
      by_cases hr : r F key x = x
      · have hI : I F x = 0 := by
          unfold r at hr
          by_cases hh : half F key (F.iv x)
          · rw [ite_pos' _ _ hh] at hr
            apply I_pm_one F x
            have := F.iv_mul x h.1
            rw [hr] at this; exact this
          · rw [ite_neg' _ _ hh] at hr
            exfalso; apply hx2
            have h1 := F.iv_mul x h.1
            have h2 : F.iv x = F.K.neg x := by
              have := congrArg F.K.neg hr; rw [neg_neg] at this; exact this
            rw [h2] at h1
            have : F.K.mul x x = F.K.neg (F.K.mul (F.K.neg x) x) := by lib_ring
            rw [this, h1]
        rw [hI]; lib_int
      · have hq : FinPairing.eqI (r F key x) x = 0 := by unfold FinPairing.eqI; rw [ite_neg' _ _ hr]
        rw [hq]; lib_int
  · have hJ : J F key x = 0 := by
      unfold J
      by_cases hx0 : x = F.K.zero
      · rw [hx0, I_zero]; lib_int
      · have hnh : ¬ half F key x := fun hh => h ⟨hx0, hh⟩
        rw [ltI_nhalf F key x hnh]; lib_int
    rw [hJ]; lib_int

/-- **H ≡ I(i) (mod 2)**: H = I(i) + 2 H₂. -/
theorem H_mod (hkey : ∀ x y, key x = key y → x = y) (i : R)
    (hi : F.K.mul i i = F.K.neg F.K.one) :
    H F key = I F i + 2 * sumK Z (fun x => FinPairing.ltI key x (rho F key x) * J F key x) F.els := by
  have hm1 : chi F (F.K.neg F.K.one) = 1 := by
    have hi0 := i_ne_zero F i hi
    rw [← hi]; exact chi_sq F i hi0
  have hp := FinPairing.pairing key hkey (rho F key) (rho_invol F key hkey) (J F key) (J_rho F key hkey hm1) F.els (F.comp)
  show sumK Z (J F key) F.els = _
  rw [hp, sumK_ext Z _ (fun x => Z.add (Z.mul (delta Z x i) (J F key x)) (Z.mul (delta Z x (F.K.neg i)) (J F key x))) (fixed_pt F key i hi), sumK_add, pick Z F.els (F.comp) (J F key) i,
    pick Z F.els (F.comp) (J F key) (F.K.neg i)]
  have hJm : J F key (F.K.neg i) = FinPairing.ltI key (F.K.neg i) i * I F i := by
    unfold J; rw [neg_neg, I_neg F hm1]
  have hi0 := i_ne_zero F i hi
  have hs := FinPairing.lt_split key hkey i (F.K.neg i)
  have he : FinPairing.eqI (F.K.neg i) i = 0 := ite_neg' _ _ (fun e => FinMoment.two_ne F i hi0 e.symm)
  rw [he] at hs
  rw [hJm]
  show FinPairing.ltI key i (F.K.neg i) * I F i + FinPairing.ltI key (F.K.neg i) i * I F i + 2 * _ = _
  calc FinPairing.ltI key i (F.K.neg i) * I F i + FinPairing.ltI key (F.K.neg i) i * I F i + 2 * sumK Z (fun x => FinPairing.ltI key x (rho F key x) * J F key x) F.els
      = (0 + FinPairing.ltI key i (F.K.neg i) + FinPairing.ltI key (F.K.neg i) i) * I F i + 2 * sumK Z (fun x => FinPairing.ltI key x (rho F key x) * J F key x) F.els := by lib_int
    _ = _ := by rw [hs]; lib_int

/-- **The mod-8 congruence**: Σ_x χ(x³ − x) = 3 − p + 4 I(i) + 8 H₂. -/
theorem sign_mod8 (hkey : ∀ x y, key x = key y → x = y) (i : R)
    (hi : F.K.mul i i = F.K.neg F.K.one) :
    sumK Z (fun x => chi F (f F x)) F.els
      = 3 + -1 * PP F + 4 * I F i + 8 * sumK Z (fun x => FinPairing.ltI key x (rho F key x) * J F key x) F.els := by
  have hi0 := i_ne_zero F i hi
  have hm1 : chi F (F.K.neg F.K.one) = 1 := by rw [← hi]; exact chi_sq F i hi0
  rw [S_eq F key hkey hm1, H_mod F key hkey i hi]
  lib_int

end FinSign

#print axioms FinSign.chi_f_split
#print axioms FinSign.f_neg
#print axioms FinSign.I_neg
#print axioms FinSign.f_zero_iff
#print axioms FinSign.I_zero
#print axioms FinSign.roots_f
#print axioms FinSign.sum_I
#print axioms FinSign.S_eq
#print axioms FinSign.iv_neg_one
#print axioms FinSign.iv_neg
#print axioms FinSign.I_inv
#print axioms FinSign.neg_neg
#print axioms FinSign.half_or
#print axioms FinSign.half_not_both
#print axioms FinSign.iv_ne_zero
#print axioms FinSign.r_half
#print axioms FinSign.r_ne_zero
#print axioms FinSign.iv_r
#print axioms FinSign.r_r
#print axioms FinSign.rho_invol
#print axioms FinSign.ltI_half
#print axioms FinSign.ltI_nhalf
#print axioms FinSign.I_r
#print axioms FinSign.J_rho
#print axioms FinSign.iv_unique
#print axioms FinSign.sq_roots
#print axioms FinSign.I_pm_one
#print axioms FinSign.i_ne_zero
#print axioms FinSign.fixed_pt
#print axioms FinSign.H_mod
#print axioms FinSign.sign_mod8
