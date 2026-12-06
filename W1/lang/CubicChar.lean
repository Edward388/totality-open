/-
  lang/CubicChar — G2 (T43): the cubic character of 𝔽_p with values in ℤ[ω].

  p = 6n + 7 prime, N = (p − 1)/3 = 2n + 2, w ∈ 𝔽_p with w ≠ 1, w³ = 1 (CycloSplit). For x ≠ 0, t = x^N has t³ = 1, so t ∈ {1, w, w²};
  χ(x) = 1, ω, ω² accordingly (χ(0) = 0), in ℤ[ω] = Cyclo3.cyc3 ℤ.
    cancel, wsum, cube_cases     a ≠ 0, ab = 0 ⇒ b = 0;  w² + w + 1 = 0;  t³ = 1 ⇒ t ∈ {1, w, w²}
    exists_i, val_of, reduce     x^N = w^i (i < 3) and then χ(x) = ω^i
    chi3_mul                     χ(xy) = χ(x)χ(y)
    chi3_neg1                    χ(−1) = 1  (N even)
    chi3_sum                     Σ_x χ(x) = 0
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Cyclo3
import W1.lang.ConicSum
import W1.lang.CycloSplit

namespace CubicChar

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (n : Nat)

def chi3 (w : Zp (6 * n + 5 + 1)) (x : Zp (6 * n + 5 + 1)) : Int × Int :=
  if x = (ring (6 * n + 5 + 1)).zero then (0, 0) else if pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = (ring (6 * n + 5 + 1)).one then (1, 0) else if pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = w then (0, 1) else (-1, -1)

def om : Int × Int := (0, 1)

theorem cancel (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (a b : Zp (6 * n + 5 + 1)) (ha : a ≠ (ring (6 * n + 5 + 1)).zero) (h : (ring (6 * n + 5 + 1)).mul a b = (ring (6 * n + 5 + 1)).zero) : b = (ring (6 * n + 5 + 1)).zero := by
  have hv := inv_exists (6 * n + 5) hpr a ha
  calc b = (ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one b := ((ring (6 * n + 5 + 1)).one_mul b).symm
    _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) a (6 * n + 5)) a) b := by rw [hv]
    _ = (ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) a (6 * n + 5)) ((ring (6 * n + 5 + 1)).mul a b) := by lib_ring
    _ = (ring (6 * n + 5 + 1)).zero := by rw [h, mul_zero]

theorem sub_ne (a b : Zp (6 * n + 5 + 1)) (h : a ≠ b) : (ring (6 * n + 5 + 1)).add a ((ring (6 * n + 5 + 1)).neg b) ≠ (ring (6 * n + 5 + 1)).zero := fun e => h (by
  calc a = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add a ((ring (6 * n + 5 + 1)).neg b)) b := by lib_ring
    _ = b := by rw [e, (ring (6 * n + 5 + 1)).zero_add])

theorem eq_of_sub (a b : Zp (6 * n + 5 + 1)) (h : (ring (6 * n + 5 + 1)).add a ((ring (6 * n + 5 + 1)).neg b) = (ring (6 * n + 5 + 1)).zero) : a = b := by
  calc a = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add a ((ring (6 * n + 5 + 1)).neg b)) b := by lib_ring
    _ = b := by rw [h, (ring (6 * n + 5 + 1)).zero_add]

theorem wsum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) w) (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).zero := by
  apply cancel n hpr ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) _ (sub_ne n w (ring (6 * n + 5 + 1)).one hw1)
  have h3 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w = (ring (6 * n + 5 + 1)).one := by
    have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
    rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3
  rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) w) (ring (6 * n + 5 + 1)).one) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) by lib_ring, h3]
  lib_ring

theorem cube_cases (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (t : Zp (6 * n + 5 + 1)) (ht : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul t t) t = (ring (6 * n + 5 + 1)).one) : t = (ring (6 * n + 5 + 1)).one ∨ t = w ∨ t = (ring (6 * n + 5 + 1)).mul w w := by
  have hS := wsum n hpr w hw1 hw3
  have h3 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w = (ring (6 * n + 5 + 1)).one := by
    have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
    rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3
  have hP : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg w)) ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul w w)))) = (ring (6 * n + 5 + 1)).zero := by
    rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg w)) ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul w w))))
        = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul t t) t) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) w) (ring (6 * n + 5 + 1)).one) ((ring (6 * n + 5 + 1)).mul t t))))
            ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) w) (ring (6 * n + 5 + 1)).one) t)) ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) ((ring (6 * n + 5 + 1)).add t ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one))) by lib_ring,
      ht, hS, h3]
    lib_ring
  by_cases h1 : t = (ring (6 * n + 5 + 1)).one
  · exact Or.inl h1
  · have h2 := cancel n hpr _ _ (sub_ne n t (ring (6 * n + 5 + 1)).one h1) hP
    by_cases hw : t = w
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (eq_of_sub n _ _ (cancel n hpr _ _ (sub_ne n t w hw) h2)))

theorem w_ne_zero (w : Zp (6 * n + 5 + 1)) (_hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : w ≠ (ring (6 * n + 5 + 1)).zero := fun e => by
  rw [e] at hw3
  have : pw (ring (6 * n + 5 + 1)) (ring (6 * n + 5 + 1)).zero 3 = (ring (6 * n + 5 + 1)).zero := mul_zero (ring (6 * n + 5 + 1)) _
  rw [this] at hw3
  exact PowerSum.one_ne_zero' (6 * n + 5) hw3.symm

theorem ww_ne_one (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (ring (6 * n + 5 + 1)).mul w w ≠ (ring (6 * n + 5 + 1)).one := fun e => hw1 (by
  have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
  rw [this, (ring (6 * n + 5 + 1)).one_mul, e, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3)

theorem ww_ne_w (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (ring (6 * n + 5 + 1)).mul w w ≠ w := fun e => hw1 (by
  have h : (ring (6 * n + 5 + 1)).mul w ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) = (ring (6 * n + 5 + 1)).zero := by
    rw [show (ring (6 * n + 5 + 1)).mul w ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).neg w) by lib_ring, e]; lib_ring
  exact eq_of_sub n _ _ (cancel n hpr _ _ (w_ne_zero n w hw1 hw3) h))

theorem xN3 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) :
    (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x (2 * n + 2)) (pw (ring (6 * n + 5 + 1)) x (2 * n + 2))) (pw (ring (6 * n + 5 + 1)) x (2 * n + 2)) = (ring (6 * n + 5 + 1)).one := by
  have e : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x (2 * n + 2)) (pw (ring (6 * n + 5 + 1)) x (2 * n + 2))) (pw (ring (6 * n + 5 + 1)) x (2 * n + 2)) = pw (ring (6 * n + 5 + 1)) (pw (ring (6 * n + 5 + 1)) x (2 * n + 2)) 3 := by
    show _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one _) _) _; rw [(ring (6 * n + 5 + 1)).one_mul]
  rw [e, TwoPower.pwpow, show (2 * n + 2) * 3 = 6 * n + 5 + 1 by lib_nat]
  exact unit_pow (6 * n + 5) hpr x hx

theorem exists_i (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) : ∃ i, i < 3 ∧ pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = pw (ring (6 * n + 5 + 1)) w i := by
  cases cube_cases n hpr w hw1 hw3 _ (xN3 n hpr x hx) with
  | inl h => exact ⟨0, Nat.zero_lt_succ 2, h⟩
  | inr h =>
    cases h with
    | inl h => exact ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1), by rw [h]; exact ((ring (6 * n + 5 + 1)).one_mul w).symm⟩
    | inr h => exact ⟨2, Nat.lt_succ_self 2, by rw [h]; show _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w; rw [(ring (6 * n + 5 + 1)).one_mul]⟩

theorem val_of (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) (i : Nat) (hi : i < 3) (h : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = pw (ring (6 * n + 5 + 1)) w i) :
    chi3 n w x = pw (Cyclo3.cyc3 LibInt.intR) om i := by
  unfold chi3
  rw [ite_neg' _ _ hx]
  match i, hi with
  | 0, _ => rw [ite_pos' _ _ (show pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = (ring (6 * n + 5 + 1)).one from h)]; rfl
  | 1, _ =>
    have h1 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = w := h.trans ((ring (6 * n + 5 + 1)).one_mul w)
    rw [ite_neg' _ _ (by rw [h1]; exact hw1), ite_pos' _ _ h1]; rfl
  | 2, _ =>
    have h2 : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = (ring (6 * n + 5 + 1)).mul w w := h.trans (by show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w = _; rw [(ring (6 * n + 5 + 1)).one_mul])
    rw [ite_neg' _ _ (by rw [h2]; exact ww_ne_one n w hw1 hw3), ite_neg' _ _ (by rw [h2]; exact ww_ne_w n hpr w hw1 hw3)]; rfl
  | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

theorem om3 : pw (Cyclo3.cyc3 LibInt.intR) om 3 = (Cyclo3.cyc3 LibInt.intR).one := rfl

theorem reduce (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : ∀ k, ∃ k', k' < 3 ∧ pw (ring (6 * n + 5 + 1)) w k = pw (ring (6 * n + 5 + 1)) w k' ∧ pw (Cyclo3.cyc3 LibInt.intR) om k = pw (Cyclo3.cyc3 LibInt.intR) om k'
  | 0 => ⟨0, Nat.zero_lt_succ 2, rfl, rfl⟩
  | k + 1 => by
    match reduce w hw1 hw3 k with
    | ⟨k', hk', e1, e2⟩ =>
      match k', hk' with
      | 0, _ => exact ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1), by show (ring (6 * n + 5 + 1)).mul _ w = (ring (6 * n + 5 + 1)).mul _ w; rw [e1], by show (Cyclo3.cyc3 LibInt.intR).mul _ om = (Cyclo3.cyc3 LibInt.intR).mul _ om; rw [e2]⟩
      | 1, _ => exact ⟨2, Nat.lt_succ_self 2, by show (ring (6 * n + 5 + 1)).mul _ w = (ring (6 * n + 5 + 1)).mul _ w; rw [e1], by show (Cyclo3.cyc3 LibInt.intR).mul _ om = (Cyclo3.cyc3 LibInt.intR).mul _ om; rw [e2]⟩
      | 2, _ => exact ⟨0, Nat.zero_lt_succ 2, by show (ring (6 * n + 5 + 1)).mul _ w = _; rw [e1]; exact hw3, by show (Cyclo3.cyc3 LibInt.intR).mul _ om = _; rw [e2]; rfl⟩
      | j + 3, hj => exact absurd hj (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 j) h))

theorem pw_one'' {S : Type} (K : CRing S) : ∀ k, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (pw K K.one k) K.one = K.one; rw [pw_one'' K k]; exact K.one_mul _

theorem chi3_zero (w : Zp (6 * n + 5 + 1)) : chi3 n w (ring (6 * n + 5 + 1)).zero = (0, 0) := by unfold chi3; rw [ite_pos' _ _ rfl]

/-- **χ(xy) = χ(x)χ(y).** -/
theorem chi3_mul (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x y : Zp (6 * n + 5 + 1)) : chi3 n w ((ring (6 * n + 5 + 1)).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w x) (chi3 n w y) := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx, zero_mul', chi3_zero]; exact (zero_mul' (Cyclo3.cyc3 LibInt.intR) _).symm
  by_cases hy : y = (ring (6 * n + 5 + 1)).zero
  · rw [hy, mul_zero, chi3_zero]; exact (mul_zero (Cyclo3.cyc3 LibInt.intR) _).symm
  have hxy : (ring (6 * n + 5 + 1)).mul x y ≠ (ring (6 * n + 5 + 1)).zero := fun e => hy (cancel n hpr x y hx e)
  match exists_i n hpr w hw1 hw3 x hx, exists_i n hpr w hw1 hw3 y hy with
  | ⟨i, hi, ei⟩, ⟨j, hj, ej⟩ =>
    match reduce n w hw1 hw3 (i + j) with
    | ⟨k, hk, e1, e2⟩ =>
      have hxyN : pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).mul x y) (2 * n + 2) = pw (ring (6 * n + 5 + 1)) w k := by
        rw [pw_mul, ei, ej, ← HasseCM.pw_add', e1]
      rw [val_of n hpr w hw1 hw3 _ hxy k hk hxyN, val_of n hpr w hw1 hw3 x hx i hi ei, val_of n hpr w hw1 hw3 y hy j hj ej, ← e2,
        HasseCM.pw_add']

/-- **χ(−1) = 1.** -/
theorem chi3_neg1 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : chi3 n w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) = (Cyclo3.cyc3 LibInt.intR).one := by
  have hne : (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := fun e => PowerSum.one_ne_zero' (6 * n + 5) (by
    calc (ring (6 * n + 5 + 1)).one = (ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) := (neg_neg' (ring (6 * n + 5 + 1)) _).symm
      _ = (ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).zero := by rw [e]
      _ = (ring (6 * n + 5 + 1)).zero := by lib_ring)
  have h : pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) (2 * n + 2) = pw (ring (6 * n + 5 + 1)) w 0 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by lib_nat, ← TwoPower.pwpow]
    rw [show pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) 2 = (ring (6 * n + 5 + 1)).one by show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one _) _ = _; lib_ring]
    exact pw_one'' (ring (6 * n + 5 + 1)) (n + 1)
  exact val_of n hpr w hw1 hw3 _ hne 0 (Nat.zero_lt_succ 2) h

theorem int3 (b : Int) (h : 3 * b = 0) : b = 0 := by
  cases LibInt.int_noZD _ _ h with
  | inl h3 => exact absurd (Int.ofNat.inj (h3 : Int.ofNat 3 = Int.ofNat 0)) (fun e => Nat.noConfusion e)
  | inr h' => exact h'

/-- **Σ_x χ(x) = 0.** -/
theorem chi3_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1)) = (Cyclo3.cyc3 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (6 * n + 5) hpr (2 * n + 1) (by rw [show 6 * n + 5 = (2 * n + 1 + 1) + (4 * n + 3) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have hre := reindex (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) ((ring (6 * n + 5 + 1)).mul x0) ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x0 (6 * n + 5)))
      (fun x => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, inv_exists (6 * n + 5) hpr x0 hx0, (ring (6 * n + 5 + 1)).one_mul])
      (fun y => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, (ring (6 * n + 5 + 1)).mul_comm x0, inv_exists (6 * n + 5) hpr x0 hx0, (ring (6 * n + 5 + 1)).one_mul]) (chi3 n w)
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun x => chi3 n w ((ring (6 * n + 5 + 1)).mul x0 x)) (CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1))
        = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w x0) (sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1))) := by
      rw [mul_sumK]
      exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => chi3_mul n hpr w hw1 hw3 x0 x) _
    rw [e] at hre
    generalize sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1)) = S at hre ⊢
    match exists_i n hpr w hw1 hw3 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      rw [val_of n hpr w hw1 hw3 x0 hx0 i hi ei] at hre
      match S, i, hi with
      | (a, b), 0, _ => exact absurd ei hn
      | (a, b), 1, _ =>
        have h1 : (Cyclo3.c3mul LibInt.intR (0, 1) (a, b)).1 = a := congrArg Prod.fst hre
        have h2 : (Cyclo3.c3mul LibInt.intR (0, 1) (a, b)).2 = b := congrArg Prod.snd hre
        change 0 * a + -(1 * b) = a at h1
        change 0 * b + 1 * a + -(1 * b) = b at h2
        rw [← h1] at h2
        have hb : b = 0 := int3 b (by rw [show (3 : Int) * b = b - (0 * b + 1 * (0 * a + -(1 * b)) + -(1 * b)) by lib_int, h2]; lib_int)
        have ha : a = 0 := by rw [← h1, hb]; lib_int
        rw [ha, hb]; rfl
      | (a, b), 2, _ =>
        have h1 : (Cyclo3.c3mul LibInt.intR (-1, -1) (a, b)).1 = a := congrArg Prod.fst hre
        have h2 : (Cyclo3.c3mul LibInt.intR (-1, -1) (a, b)).2 = b := congrArg Prod.snd hre
        change -1 * a + -(-1 * b) = a at h1
        change -1 * b + -1 * a + -(-1 * b) = b at h2
        have hb' : b = -a := by
          calc b = -1 * b + -1 * a + -(-1 * b) := h2.symm
            _ = -a := by lib_int
        rw [hb'] at h1
        have ha : a = 0 := int3 a (by rw [show (3 : Int) * a = a - (-1 * a + -(-1 * -a)) by lib_int, h1]; lib_int)
        have hb : b = 0 := by rw [hb', ha]; lib_int
        rw [ha, hb]; rfl
      | _, k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

end CubicChar

#print axioms CubicChar.cancel
#print axioms CubicChar.wsum
#print axioms CubicChar.cube_cases
#print axioms CubicChar.val_of
#print axioms CubicChar.reduce
#print axioms CubicChar.chi3_mul
#print axioms CubicChar.chi3_neg1
#print axioms CubicChar.chi3_sum
