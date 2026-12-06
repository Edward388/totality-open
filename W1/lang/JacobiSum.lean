/-
  lang/JacobiSum — G2 (T43): the character sums behind the cubic Jacobi sum.

  p = 6n + 7, χ = CubicChar.chi3 (values 0, 1, ω, ω² in ℤ[ω]), χ̄ = χ² (cb), ι(x) = x^(p−2) (ι(0) = 0), J = Σ_t χ(t) χ(1 − t).
    chi_one, chi_cube, cb_mul, chi_iv      χ(1) = 1, χ χ̄ = 1 off 0, χ̄ multiplicative, χ(ι x) = χ̄(x)
    kill, cb_sum                           (1 − ω^i) S = 0 (i = 1, 2) ⇒ S = 0;  Σ χ̄ = 0
    D_zero, D_ne                           Σ_b χ(b) χ̄(b) = p − 1;  c ≠ 0: Σ_b χ(c + b) χ̄(b) = −1
    S_zero, S_ne                           Σ_a χ(a) χ(−a) = 0;  c ≠ 0: Σ_a χ(a) χ(c − a) = χ̄(c) J
  In ℤ[ω][C_p] these say g(χ) g(χ̄) = pζ⁰ − N and g(χ)² = J g(χ̄) (next file), whence J J̄ = p.
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.CubicChar

namespace JacobiSum

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar

variable (n : Nat)

def cb (w x : Zp (6 * n + 5 + 1)) : Int × Int := (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w x) (chi3 n w x)
def iv (x : Zp (6 * n + 5 + 1)) : Zp (6 * n + 5 + 1) := pw (ring (6 * n + 5 + 1)) x (6 * n + 5)
def LL : List (Zp (6 * n + 5 + 1)) := CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1)
def J (w : Zp (6 * n + 5 + 1)) : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun t => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w t) (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg t)))) (LL n)

theorem iv_mul (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) : (ring (6 * n + 5 + 1)).mul (iv n x) x = (ring (6 * n + 5 + 1)).one := inv_exists (6 * n + 5) hpr x hx

theorem iv_zero : iv n (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).zero := HasseCM.pw_zero_succ (ring (6 * n + 5 + 1)) (6 * n + 4)

theorem iv_mulmul (x y : Zp (6 * n + 5 + 1)) : iv n ((ring (6 * n + 5 + 1)).mul x y) = (ring (6 * n + 5 + 1)).mul (iv n x) (iv n y) := pw_mul (ring (6 * n + 5 + 1)) x y (6 * n + 5)

theorem iv_iv (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) : iv n (iv n x) = x := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx, iv_zero, iv_zero]
  · show pw (ring (6 * n + 5 + 1)) (pw (ring (6 * n + 5 + 1)) x (6 * n + 5)) (6 * n + 5) = x
    rw [TwoPower.pwpow, show (6 * n + 5) * (6 * n + 5) = (6 * n + 5 + 1) * (6 * n + 4) + 1 by lib_nat,
      HasseCM.pw_add', ← TwoPower.pwpow, unit_pow (6 * n + 5) hpr x hx, TwoPower.pwone, (ring (6 * n + 5 + 1)).one_mul]
    exact (ring (6 * n + 5 + 1)).one_mul x

theorem one_ne_zero'' : (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero := PowerSum.one_ne_zero' (6 * n + 5)

theorem chi_one (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : chi3 n w (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).one :=
  val_of n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (one_ne_zero'' n) 0 (Nat.zero_lt_succ 2) (pw_one'' (ring (6 * n + 5 + 1)) _)

theorem chi_cube (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) : (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w x) (cb n w x) = (Cyclo3.cyc3 LibInt.intR).one := by
  match exists_i n hpr w hw1 hw3 x hx with
  | ⟨i, hi, ei⟩ =>
    unfold cb; rw [val_of n hpr w hw1 hw3 x hx i hi ei]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

theorem cb_mul (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x y : Zp (6 * n + 5 + 1)) : cb n w ((ring (6 * n + 5 + 1)).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul (cb n w x) (cb n w y) := by
  unfold cb; rw [chi3_mul n hpr w hw1 hw3]; lib_ring

theorem chi_iv (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) : chi3 n w (iv n x) = cb n w x := by
  have h1 : (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (iv n x)) (chi3 n w x) = (Cyclo3.cyc3 LibInt.intR).one := by rw [← chi3_mul n hpr w hw1 hw3, iv_mul n hpr x hx, chi_one n hpr w hw1 hw3]
  have h2 := chi_cube n hpr w hw1 hw3 x hx
  calc chi3 n w (iv n x) = (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (iv n x)) ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w x) (cb n w x)) := by rw [h2]; lib_ring
    _ = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w (iv n x)) (chi3 n w x)) (cb n w x) := by lib_ring
    _ = cb n w x := by rw [h1]; lib_ring

/-- (1 − ω^i) S = 0 for i = 1, 2 ⇒ S = 0. -/
theorem kill (S c : Int × Int) (hc : c = pw (Cyclo3.cyc3 LibInt.intR) om 1 ∨ c = pw (Cyclo3.cyc3 LibInt.intR) om 2) (h : (Cyclo3.cyc3 LibInt.intR).mul c S = S) : S = (Cyclo3.cyc3 LibInt.intR).zero := by
  match S, hc with
  | (a, b), Or.inl hc =>
    rw [hc] at h
    have h1 : (Cyclo3.c3mul LibInt.intR (0, 1) (a, b)).1 = a := congrArg Prod.fst h
    have h2 : (Cyclo3.c3mul LibInt.intR (0, 1) (a, b)).2 = b := congrArg Prod.snd h
    change 0 * a + -(1 * b) = a at h1
    change 0 * b + 1 * a + -(1 * b) = b at h2
    rw [← h1] at h2
    have hb : b = 0 := int3 b (by rw [show (3 : Int) * b = b - (0 * b + 1 * (0 * a + -(1 * b)) + -(1 * b)) by lib_int, h2]; lib_int)
    have ha : a = 0 := by rw [← h1, hb]; lib_int
    rw [ha, hb]; rfl
  | (a, b), Or.inr hc =>
    rw [hc] at h
    have h1 : (Cyclo3.c3mul LibInt.intR (-1, -1) (a, b)).1 = a := congrArg Prod.fst h
    have h2 : (Cyclo3.c3mul LibInt.intR (-1, -1) (a, b)).2 = b := congrArg Prod.snd h
    change -1 * a + -(-1 * b) = a at h1
    change -1 * b + -1 * a + -(-1 * b) = b at h2
    have hb' : b = -a := by
      calc b = -1 * b + -1 * a + -(-1 * b) := h2.symm
        _ = -a := by lib_int
    rw [hb'] at h1
    have ha : a = 0 := int3 a (by rw [show (3 : Int) * a = a - (-1 * a + -(-1 * -a)) by lib_int, h1]; lib_int)
    have hb : b = 0 := by rw [hb', ha]; lib_int
    rw [ha, hb]; rfl

theorem sum_scale (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (F : Zp (6 * n + 5 + 1) → Int × Int) (x0 : Zp (6 * n + 5 + 1)) (hx0 : x0 ≠ (ring (6 * n + 5 + 1)).zero) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun x => F ((ring (6 * n + 5 + 1)).mul x0 x)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) F (LL n) :=
  reindex (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) ((ring (6 * n + 5 + 1)).mul x0) ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) x0 (6 * n + 5)))
    (fun x => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, inv_exists (6 * n + 5) hpr x0 hx0, (ring (6 * n + 5 + 1)).one_mul])
    (fun y => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, (ring (6 * n + 5 + 1)).mul_comm x0, inv_exists (6 * n + 5) hpr x0 hx0, (ring (6 * n + 5 + 1)).one_mul]) F

/-- **Σ χ̄ = 0.** -/
theorem cb_sum (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
  match PowerSum.exists_nonroot (6 * n + 5) hpr (2 * n + 1) (by rw [show 6 * n + 5 = (2 * n + 1 + 1) + (4 * n + 3) by lib_nat]; exact Nat.le_add_right _ _) with
  | ⟨x0, hx0, hn⟩ =>
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun x => cb n w ((ring (6 * n + 5 + 1)).mul x0 x)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (cb n w x0) (sumK (Cyclo3.cyc3 LibInt.intR) (cb n w) (LL n)) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => cb_mul n hpr w hw1 hw3 x0 x) _
    have hre := sum_scale n hpr (cb n w) x0 hx0
    rw [e] at hre
    match exists_i n hpr w hw1 hw3 x0 hx0 with
    | ⟨i, hi, ei⟩ =>
      have hcb : cb n w x0 = pw (Cyclo3.cyc3 LibInt.intR) om 1 ∨ cb n w x0 = pw (Cyclo3.cyc3 LibInt.intR) om 2 := by
        unfold cb; rw [val_of n hpr w hw1 hw3 x0 hx0 i hi ei]
        match i, hi with
        | 0, _ => exact absurd ei hn
        | 1, _ => exact Or.inr rfl
        | 2, _ => exact Or.inl rfl
        | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))
      exact kill _ _ hcb hre

theorem sum_one : ∀ k, sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (CMInert.allZ (6 * n + 5 + 1) k) = (Int.ofNat k, 0)
  | 0 => rfl
  | k + 1 => by
    show sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (CMInert.allZ (6 * n + 5 + 1) k ++ [mk (6 * n + 5 + 1) k]) = _
    rw [sumK_append, sum_one k]
    show ((Int.ofNat k, (0 : Int)).1 + ((1 : Int) + 0), (Int.ofNat k, (0 : Int)).2 + ((0 : Int) + 0)) = (Int.ofNat (k + 1), 0)
    rfl

theorem delta_sum1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero) (LL n) = (Cyclo3.cyc3 LibInt.intR).one := CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) (ring (6 * n + 5 + 1)).zero

/-- **Σ_b χ(b) χ̄(b) = p − 1.** -/
theorem D_zero (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w b) (cb n w b)) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1) - 1, 0) := by
  have pt : ∀ b, (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w b) (cb n w b) = (Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) := fun b => by
    by_cases hb : b = (ring (6 * n + 5 + 1)).zero
    · rw [hb, chi3_zero]; unfold delta; rw [ite_pos' _ _ rfl]; show (Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero _ = _; rw [zero_mul']; lib_ring
    · rw [chi_cube n hpr w hw1 hw3 b hb]; unfold delta; rw [ite_neg' _ _ hb]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ pt, sumK_add]
  unfold LL
  rw [sum_one]
  rw [show CMInert.allZ (6 * n + 5 + 1) (6 * n + 5 + 1 + 1) = LL n from rfl]
  have hneg : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) (sumK (Cyclo3.cyc3 LibInt.intR) (fun b => delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero) (LL n)) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by lib_ring) _
    rw [e, delta_sum1]; lib_ring
  rw [hneg]; rfl

theorem shift1 (G : Zp (6 * n + 5 + 1) → Int × Int) : sumK (Cyclo3.cyc3 LibInt.intR) (fun y => G ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) G (LL n) :=
  reindex (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (fun y => (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y) (fun y => (ring (6 * n + 5 + 1)).add y ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one))
    (fun x => by lib_ring) (fun y => by lib_ring) G

/-- **c ≠ 0: Σ_b χ(c + b) χ̄(b) = −1.** -/
theorem D_ne (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add c b)) (cb n w b)) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
  have pt : ∀ b, (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add c b)) (cb n w b)
      = (Cyclo3.cyc3 LibInt.intR).add (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul c (iv n b)))) ((Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) := fun b => by
    by_cases hb : b = (ring (6 * n + 5 + 1)).zero
    · rw [hb, iv_zero, mul_zero, show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).one by lib_ring, chi_one n hpr w hw1 hw3]
      unfold cb delta; rw [chi3_zero, ite_pos' _ _ rfl]
      show (Cyclo3.cyc3 LibInt.intR).mul _ ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero) = _
      rw [zero_mul', mul_zero]; lib_ring
    · rw [← chi_iv n hpr w hw1 hw3 b hb, ← chi3_mul n hpr w hw1 hw3]
      unfold delta; rw [ite_neg' _ _ hb]
      have e : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add c b) (iv n b) = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul c (iv n b)) := by
        rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).add c b) (iv n b) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul (iv n b) b) ((ring (6 * n + 5 + 1)).mul c (iv n b)) by lib_ring, iv_mul n hpr b hb]
      rw [e]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ pt, sumK_add]
  have hc' : (ring (6 * n + 5 + 1)).mul (iv n c) c = (ring (6 * n + 5 + 1)).one := iv_mul n hpr c hc
  have h1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul c (iv n b)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
    have hre := reindex (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (fun b => (ring (6 * n + 5 + 1)).mul c (iv n b)) (fun y => iv n ((ring (6 * n + 5 + 1)).mul (iv n c) y))
      (fun x => by rw [← (ring (6 * n + 5 + 1)).mul_assoc, hc', (ring (6 * n + 5 + 1)).one_mul, iv_iv n hpr])
      (fun y => by rw [iv_iv n hpr, ← (ring (6 * n + 5 + 1)).mul_assoc, (ring (6 * n + 5 + 1)).mul_comm c, hc', (ring (6 * n + 5 + 1)).one_mul]) (fun y => chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y))
    exact hre.trans ((shift1 n _).trans (chi3_sum n hpr w hw1 hw3))
  have h2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).neg (delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero)) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one) (sumK (Cyclo3.cyc3 LibInt.intR) (fun b => delta (Cyclo3.cyc3 LibInt.intR) b (ring (6 * n + 5 + 1)).zero) (LL n)) := by
      rw [mul_sumK]; exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by lib_ring) _
    rw [e, delta_sum1]; lib_ring
  rw [h1, h2]; lib_ring

/-- **Σ_a χ(a) χ(−a) = 0.** -/
theorem S_zero (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := by
  rw [← cb_sum n hpr w hw1 hw3]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by
    rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg a) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) a by lib_ring, chi3_mul n hpr w hw1 hw3, chi3_neg1 n hpr w hw1 hw3]
    unfold cb; lib_ring) _

/-- **c ≠ 0: Σ_a χ(a) χ(c − a) = χ̄(c) J.** -/
theorem S_ne (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) = (Cyclo3.cyc3 LibInt.intR).mul (cb n w c) (J n w) := by
  rw [← sum_scale n hpr _ c hc]
  unfold J; rw [mul_sumK]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => by
    rw [show (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c t)) = (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg t)) by lib_ring, chi3_mul n hpr w hw1 hw3, chi3_mul n hpr w hw1 hw3]
    unfold cb; lib_ring) _

end JacobiSum

#print axioms JacobiSum.iv_mul
#print axioms JacobiSum.iv_zero
#print axioms JacobiSum.iv_mulmul
#print axioms JacobiSum.iv_iv
#print axioms JacobiSum.chi_one
#print axioms JacobiSum.chi_cube
#print axioms JacobiSum.cb_mul
#print axioms JacobiSum.chi_iv
#print axioms JacobiSum.kill
#print axioms JacobiSum.sum_scale
#print axioms JacobiSum.cb_sum
#print axioms JacobiSum.sum_one
#print axioms JacobiSum.delta_sum1
#print axioms JacobiSum.D_zero
#print axioms JacobiSum.shift1
#print axioms JacobiSum.D_ne
#print axioms JacobiSum.S_zero
#print axioms JacobiSum.S_ne
