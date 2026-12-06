/-
  lang/QuadDiagonal — T43, cycle 255: the quadrics x₁² + … + x_k² = c over 𝔽_p for every odd prime p and every k.

  p = 2m + 3, χ the Legendre symbol (QChar, integer values), e = χ(−1). #{x² = a} = 1 + χ(a) (sq_count), and
  Σ_a χ(a)χ(c − a) = −e for c ≠ 0 (ConicSum.sum_xxd), so N_{k+1}(c) = Σ_x N_k(c − x²) keeps the shape:
      N_k(c) = A_k + B_k χ(c)  (c ≠ 0),   N_k(0) = C_k,
      A' = (p − 1)A − eB + C,   B' = C − A,   C' = (p − 1)(A + eB) + C,     A_0 = B_0 = 0, C_0 = 1.
      quad_diagonal   for every k (Gauss–Jordan: the number of representations by a sum of k squares over 𝔽_p)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.ConicSum
import W1.lang.DLog
import W1.lang.PrimRoot
import W1.lang.GaussSum

namespace QuadDiagonal

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QChar ConicSum
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem sq_root (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ha0 : a ≠ (ring (2 * m + 1 + 1)).zero) (ha : pw (ring (2 * m + 1 + 1)) a (m + 1) = (ring (2 * m + 1 + 1)).one) : ∃ c, (ring (2 * m + 1 + 1)).mul c c = a := by
  match PrimRoot.primitive_root (2 * m + 1) hpr with
  | ⟨g, hg⟩ =>
    match DLog.mem_pows (2 * m + 1) g a _ (DLog.every_unit (2 * m + 1) hpr g hg a ha0) with
    | ⟨k, _, hk⟩ =>
      have h1 : pw (ring (2 * m + 1 + 1)) g (k * (m + 1)) = (ring (2 * m + 1 + 1)).one := by rw [← TwoPower.pwpow, ← hk, ha]
      match hg.2 _ h1 with
      | ⟨c, hc⟩ =>
        have h3 : k = 2 * c := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ m)
          rw [hc]; lib_nat
        refine ⟨pw (ring (2 * m + 1 + 1)) g c, ?_⟩
        rw [hk, h3, show 2 * c = c * 2 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one _) _
        lib_ring

theorem sI_add {A : Type} (F G : A → Int) (l : List A) : sumK LibInt.intR (fun x => F x + G x) l = sumK LibInt.intR F l + sumK LibInt.intR G l := sumK_add LibInt.intR F G l
theorem sI_mul {A : Type} (c : Int) (F : A → Int) (l : List A) : sumK LibInt.intR (fun x => c * F x) l = c * sumK LibInt.intR F l := (mul_sumK LibInt.intR c F l).symm
theorem sI_mulr {A : Type} (c : Int) (F : A → Int) (l : List A) : sumK LibInt.intR (fun x => F x * c) l = sumK LibInt.intR F l * c := (sumK_mul LibInt.intR c F l).symm
theorem zsum {A : Type} : ∀ l : List A, sumK LibInt.intR (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: as => by show 0 + sumK LibInt.intR (fun _ => (0 : Int)) as = 0; rw [zsum as]; rfl

theorem two_ne : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero := fun e => ne_pm m (by
  calc (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) := by rw [e]; lib_ring
    _ = (ring (2 * m + 1 + 1)).one := by lib_ring)

theorem nozd' (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x y : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul x y = (ring (2 * m + 1 + 1)).zero) : x = (ring (2 * m + 1 + 1)).zero ∨ y = (ring (2 * m + 1 + 1)).zero := nozd (2 * m + 1) hpr x y h

theorem two_roots (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul c c) = delta LibInt.intR x c + delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg c) := by
  have d : c ≠ (ring (2 * m + 1 + 1)).neg c := fun e => hc (by
    have e2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) c = (ring (2 * m + 1 + 1)).zero := by
      calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) c = (ring (2 * m + 1 + 1)).add c c := by lib_ring
        _ = (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg c) := congrArg ((ring (2 * m + 1 + 1)).add c) e
        _ = (ring (2 * m + 1 + 1)).zero := by lib_ring
    cases nozd' m hpr _ _ e2 with
    | inl h => exact absurd h (two_ne m)
    | inr h => exact h)
  unfold delta
  by_cases hx : (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).mul c c
  · rw [ite_pos' _ _ hx]
    have e : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg c)) ((ring (2 * m + 1 + 1)).add x c) = (ring (2 * m + 1 + 1)).zero := by
      rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg c)) ((ring (2 * m + 1 + 1)).add x c) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c c)) by lib_ring, hx]; lib_ring
    cases nozd' m hpr _ _ e with
    | inl h =>
      have ex : x = c := by calc x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg c)) c := by lib_ring
                                _ = c := by rw [h]; lib_ring
      rw [ite_pos' _ _ ex, ite_neg' _ _ (by rw [ex]; exact d)]; rfl
    | inr h =>
      have ex : x = (ring (2 * m + 1 + 1)).neg c := by calc x = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x c) ((ring (2 * m + 1 + 1)).neg c) := by lib_ring
                                      _ = (ring (2 * m + 1 + 1)).neg c := by rw [h]; lib_ring
      rw [ite_neg' _ _ (by rw [ex]; exact fun e => d e.symm), ite_pos' _ _ ex]; rfl
  · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by rw [e])), ite_neg' _ _ (fun e => hx (by rw [e]; lib_ring))]; rfl

/-- **#{x² = a} = 1 + χ(a).** -/
theorem sq_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun x => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) a) (L m) = 1 + chi m a := by
  have hcomp : ∀ z, sumK LibInt.intR (fun x => delta LibInt.intR x z) (L m) = 1 := fun z => CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR z
  by_cases ha : a = (ring (2 * m + 1 + 1)).zero
  · rw [ha, sumK_ext LibInt.intR _ (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (fun x => by
      unfold delta
      by_cases hx : x = (ring (2 * m + 1 + 1)).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx]; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by
          cases nozd' m hpr _ _ e with
          | inl h => exact h
          | inr h => exact h))]), hcomp, chi_zero]; rfl
  · cases Euler.euler_pm m hpr a ha with
    | inl ep =>
      match sq_root m hpr a ha ep with
      | ⟨c, hc⟩ =>
        have hc0 : c ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => ha (by rw [← hc, e0]; lib_ring)
        rw [← hc, sumK_ext LibInt.intR _ _ (fun x => two_roots m hpr c hc0 x), sI_add, hcomp, hcomp, hc, chi_one_of m a ha ep]
    | inr en =>
      have en' : pw (ring (2 * m + 1 + 1)) a (m + 1) ≠ (ring (2 * m + 1 + 1)).one := by rw [en]; exact ne_pm m
      have hz : ∀ x, delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) a = 0 := fun x => by
        unfold delta
        rw [ite_neg' _ _ (fun ex => by
          have hx0 : x ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => ha (by rw [← ex, e0]; lib_ring)
          have h1 := chi_sq m hpr x hx0
          rw [ex, chi_neg_of m a ha en'] at h1
          exact Int.noConfusion h1)]; rfl
      rw [sumK_ext LibInt.intR _ _ hz, zsum, chi_neg_of m a ha en']; rfl

/-- N_k(c) = #{x₁² + … + x_k² = c}. -/
def Nk : Nat → Zp (2 * m + 1 + 1) → Int
  | 0, c => delta LibInt.intR c (ring (2 * m + 1 + 1)).zero
  | k + 1, c => sumK LibInt.intR (fun x => Nk k ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))) (L m)

theorem hcomp : Complete LibInt.intR (L m) := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR

theorem conv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (F : Zp (2 * m + 1 + 1) → Int) : sumK LibInt.intR (fun x => F ((ring (2 * m + 1 + 1)).mul x x)) (L m) = sumK LibInt.intR (fun a => (1 + chi m a) * F a) (L m) := by
  rw [sumK_ext LibInt.intR _ (fun x => sumK LibInt.intR (fun a => delta LibInt.intR a ((ring (2 * m + 1 + 1)).mul x x) * F a) (L m)) (fun x => (FiniteRecChain.pick LibInt.intR (L m) (hcomp m) F _).symm), sumK_swap]
  exact sumK_ext LibInt.intR _ _ (fun a => by
    rw [← sq_count m hpr a, ← sI_mulr]
    exact sumK_ext LibInt.intR _ _ (fun x => by rw [delta_symm]) _) _

theorem e_val (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 1 ∨ chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = -1 := by
  have h : (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by
    calc (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero := by rw [e]
      _ = (ring (2 * m + 1 + 1)).zero := by lib_ring)
  cases Euler.euler_pm m hpr _ h with
  | inl ep => exact Or.inl (chi_one_of m _ h ep)
  | inr en => exact Or.inr (chi_neg_of m _ h (by rw [en]; exact ne_pm m))


theorem T1 : sumK LibInt.intR (fun _ : Zp (2 * m + 1 + 1) => (1 : Int)) (L m) = (Int.ofNat (2 * m + 1 + 1 + 1)) := GaussSum.sum_one m _

theorem S0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : sumK LibInt.intR (chi m) (L m) = 0 := chi_sum m hpr

theorem S1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) : sumK LibInt.intR (fun a => chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m) = 0 := by
  rw [FiniteRecChain.reindex LibInt.intR (L m) (hcomp m) (fun a => (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) (fun a => (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) (fun x => by lib_ring) (fun y => by lib_ring) (chi m)]
  exact S0 m hpr

theorem S2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) (hc : c ≠ (ring (2 * m + 1 + 1)).zero) : sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m) = -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) := by
  have hnc : (ring (2 * m + 1 + 1)).neg c ≠ (ring (2 * m + 1 + 1)).zero := fun h => hc (by calc c = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg c) := by lib_ring
                                                        _ = (ring (2 * m + 1 + 1)).zero := by rw [h]; lib_ring)
  rw [sumK_ext LibInt.intR _ (fun a => (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * chi m ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg c)))) (fun a => by
    rw [show (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg c)) by lib_ring, chi_mul m hpr, chi_mul m hpr]; lib_int),
    sI_mul, sum_xxd m hpr _ hnc]; lib_int

theorem sqchi (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) : chi m a * chi m a = 1 + -(delta LibInt.intR a (ring (2 * m + 1 + 1)).zero) := by
  unfold delta
  by_cases ha : a = (ring (2 * m + 1 + 1)).zero
  · rw [ha, chi_zero, ite_pos' _ _ rfl]; rfl
  · rw [ite_neg' _ _ ha]
    cases Euler.euler_pm m hpr a ha with
    | inl ep => rw [chi_one_of m a ha ep]; rfl
    | inr en => rw [chi_neg_of m a ha (by rw [en]; exact ne_pm m)]; rfl

theorem S3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a))) (L m) = (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) := by
  rw [sumK_ext LibInt.intR _ (fun a => (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (1 + -(delta LibInt.intR a (ring (2 * m + 1 + 1)).zero))) (fun a => by
    rw [show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) a by lib_ring, chi_mul m hpr, ← sqchi m hpr a]; lib_int),
    sI_mul, sI_add, T1 m, show sumK LibInt.intR (fun a => -(delta LibInt.intR a (ring (2 * m + 1 + 1)).zero)) (L m) = -1 by
      rw [sumK_ext LibInt.intR _ (fun a => -1 * delta LibInt.intR a (ring (2 * m + 1 + 1)).zero) (fun a => by lib_int), sI_mul, hcomp m]; rfl]

theorem Psum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : sumK LibInt.intR (fun a => 1 + chi m a) (L m) = (Int.ofNat (2 * m + 1 + 1 + 1)) := by
  rw [sI_add, T1 m, S0 m hpr]; lib_int

/-- **One step**. -/
theorem step (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat) (A B Cc : Int) (hne : ∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nk m k c = A + B * chi m c) (h0 : Nk m k (ring (2 * m + 1 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nk m (k + 1) c = ((Int.ofNat (2 * m + 1 + 1 + 1)) * A + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * B) + Cc + -A) + (Cc + -A) * chi m c) ∧
    Nk m (k + 1) (ring (2 * m + 1 + 1)).zero = (Int.ofNat (2 * m + 1 + 1 + 1)) * A + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * B * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + Cc + -A := by
  have split : ∀ c a, Nk m k ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) = A + B * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) + delta LibInt.intR a c * (Cc + -A) := fun c a => by
    by_cases ha : a = c
    · rw [ha, show (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg c) = (ring (2 * m + 1 + 1)).zero by lib_ring, h0, chi_zero, show delta LibInt.intR c c = 1 from ite_pos' _ _ rfl]; lib_int
    · have h1 : (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a) ≠ (ring (2 * m + 1 + 1)).zero := fun h => ha (by calc a = (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) := by lib_ring
                                                                    _ = c := by rw [h]; lib_ring)
      rw [hne _ h1, show delta LibInt.intR a c = 0 from ite_neg' _ _ ha]; lib_int
  have gen : ∀ c, Nk m (k + 1) c = A * (Int.ofNat (2 * m + 1 + 1 + 1)) + B * (sumK LibInt.intR (fun a => chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m) + sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (L m))
      + (1 + chi m c) * (Cc + -A) := fun c => by
    show sumK LibInt.intR (fun x => Nk m k ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x x)))) (L m) = _
    rw [conv m hpr (fun a => Nk m k ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)))]
    rw [sumK_ext LibInt.intR _ (fun a => A * (1 + chi m a) + B * (chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)) + chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) + delta LibInt.intR a c * ((1 + chi m a) * (Cc + -A))) (fun a => by
      rw [split c a]; lib_int)]
    have hpk : sumK LibInt.intR (fun a => delta LibInt.intR a c * ((1 + chi m a) * (Cc + -A))) (L m) = (1 + chi m c) * (Cc + -A) :=
      FiniteRecChain.pick LibInt.intR (L m) (hcomp m) (fun a => (1 + chi m a) * (Cc + -A)) c
    rw [sI_add, sI_add, sI_mul, sI_mul, sI_add, sI_add, T1 m, S0 m hpr, hpk]
    lib_int
  constructor
  · intro c hc
    rw [gen c, S1 m hpr c, S2 m hpr c hc]; lib_int
  · rw [gen (ring (2 * m + 1 + 1)).zero, S1 m hpr (ring (2 * m + 1 + 1)).zero, S3 m hpr, chi_zero]; lib_int

def Sq : Nat → Int × Int × Int
  | 0 => (0, 0, 1)
  | k + 1 => ((Int.ofNat (2 * m + 1 + 1 + 1)) * (Sq k).1 + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sq k).2.1) + (Sq k).2.2 + -(Sq k).1, (Sq k).2.2 + -(Sq k).1,
              (Int.ofNat (2 * m + 1 + 1 + 1)) * (Sq k).1 + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sq k).2.1 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Sq k).2.2 + -(Sq k).1)

/-- **Sums of k squares over 𝔽_p, every k.** -/
theorem quad_diagonal (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ k : Nat,
    (∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nk m k c = (Sq m k).1 + (Sq m k).2.1 * chi m c) ∧ Nk m k (ring (2 * m + 1 + 1)).zero = (Sq m k).2.2
  | 0 => by
    constructor
    · intro c hc; show delta LibInt.intR c (ring (2 * m + 1 + 1)).zero = 0 + 0 * chi m c; rw [show delta LibInt.intR c (ring (2 * m + 1 + 1)).zero = 0 from ite_neg' _ _ hc]; lib_int
    · show delta LibInt.intR (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero = 1; unfold delta; exact ite_pos' _ _ rfl
  | k + 1 => by
    have ih := quad_diagonal hpr k
    exact step m hpr k _ _ _ ih.1 ih.2

/-! ## diagonal forms with coefficients -/

/-- N_as(c) = #{Σ a_i x_i² = c} for a list of coefficients. -/
def Nf : List (Zp (2 * m + 1 + 1)) → Zp (2 * m + 1 + 1) → Int
  | [], c => delta LibInt.intR c (ring (2 * m + 1 + 1)).zero
  | a :: as, c => sumK LibInt.intR (fun x => Nf as ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))))) (L m)

theorem chi_sq_val (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) : chi m a * chi m a = 1 := by
  rw [sqchi m hpr a, show delta LibInt.intR a (ring (2 * m + 1 + 1)).zero = 0 from ite_neg' _ _ ha]; rfl

/-- #{a x² = u} = 1 + χ(a)χ(u). -/
theorem conv_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (F : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR (fun x => F ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) (L m) = sumK LibInt.intR (fun u => (1 + chi m a * chi m u) * F u) (L m) := by
  rw [conv m hpr (fun v => F ((ring (2 * m + 1 + 1)).mul a v))]
  have hi := ConicSum.iv_mul_self m hpr a ha
  rw [← FiniteRecChain.reindex LibInt.intR (L m) (hcomp m) ((ring (2 * m + 1 + 1)).mul a) ((ring (2 * m + 1 + 1)).mul (ConicSum.iv m a))
    (fun x => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, hi]; lib_ring)
    (fun y => by rw [← (ring (2 * m + 1 + 1)).mul_assoc, (ring (2 * m + 1 + 1)).mul_comm a, hi]; lib_ring) (fun u => (1 + chi m a * chi m u) * F u)]
  exact sumK_ext LibInt.intR _ _ (fun v => by
    show (1 + chi m v) * F ((ring (2 * m + 1 + 1)).mul a v) = (1 + chi m a * chi m ((ring (2 * m + 1 + 1)).mul a v)) * F ((ring (2 * m + 1 + 1)).mul a v)
    rw [chi_mul m hpr, show chi m a * (chi m a * chi m v) = (chi m a * chi m a) * chi m v by lib_int, chi_sq_val m hpr a ha]; lib_int) _

/-- **One step for a coefficient a ≠ 0** (δ = χ(a)). -/
theorem step_a (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (as : List (Zp (2 * m + 1 + 1))) (A B Cc : Int)
    (hne : ∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nf m as c = A + B * chi m c) (h0 : Nf m as (ring (2 * m + 1 + 1)).zero = Cc) :
    (∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nf m (a :: as) c = ((Int.ofNat (2 * m + 1 + 1 + 1)) * A + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * B) + Cc + -A) + chi m a * (Cc + -A) * chi m c) ∧
    Nf m (a :: as) (ring (2 * m + 1 + 1)).zero = (Int.ofNat (2 * m + 1 + 1 + 1)) * A + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * B * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + Cc + -A := by
  have split : ∀ c u, Nf m as ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u)) = A + B * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u)) + delta LibInt.intR u c * (Cc + -A) := fun c u => by
    by_cases hu : u = c
    · rw [hu, show (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg c) = (ring (2 * m + 1 + 1)).zero by lib_ring, h0, chi_zero, show delta LibInt.intR c c = 1 from ite_pos' _ _ rfl]; lib_int
    · have h1 : (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u) ≠ (ring (2 * m + 1 + 1)).zero := fun h => hu (by calc u = (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u))) := by lib_ring
                                                                    _ = c := by rw [h]; lib_ring)
      rw [hne _ h1, show delta LibInt.intR u c = 0 from ite_neg' _ _ hu]; lib_int
  have gen : ∀ c, Nf m (a :: as) c = A * (Int.ofNat (2 * m + 1 + 1 + 1)) + chi m a * B * (sumK LibInt.intR (fun u => chi m u * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u))) (L m))
      + B * sumK LibInt.intR (fun u => chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u))) (L m) + (1 + chi m a * chi m c) * (Cc + -A) := fun c => by
    show sumK LibInt.intR (fun x => Nf m as ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))))) (L m) = _
    rw [conv_a m hpr a ha (fun u => Nf m as ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u)))]
    rw [sumK_ext LibInt.intR _ (fun u => A * 1 + A * (chi m a * chi m u) + B * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u)) + chi m a * B * (chi m u * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg u)))
        + delta LibInt.intR u c * ((1 + chi m a * chi m u) * (Cc + -A))) (fun u => by rw [split c u]; lib_int)]
    have hpk : sumK LibInt.intR (fun u => delta LibInt.intR u c * ((1 + chi m a * chi m u) * (Cc + -A))) (L m) = (1 + chi m a * chi m c) * (Cc + -A) :=
      FiniteRecChain.pick LibInt.intR (L m) (hcomp m) (fun u => (1 + chi m a * chi m u) * (Cc + -A)) c
    rw [sI_add, sI_add, sI_add, sI_add, sI_mul, sI_mul, sI_mul, sI_mul, sI_mul, T1 m, S0 m hpr, hpk]
    lib_int
  constructor
  · intro c hc
    rw [gen c, S1 m hpr c, S2 m hpr c hc]; lib_int
  · rw [gen (ring (2 * m + 1 + 1)).zero, S1 m hpr (ring (2 * m + 1 + 1)).zero, S3 m hpr, chi_zero]; lib_int

/-- (A, B, C) along a coefficient list. -/
def Sf : List (Zp (2 * m + 1 + 1)) → Int × Int × Int
  | [] => (0, 0, 1)
  | a :: as => ((Int.ofNat (2 * m + 1 + 1 + 1)) * (Sf as).1 + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sf as).2.1) + (Sf as).2.2 + -(Sf as).1, chi m a * ((Sf as).2.2 + -(Sf as).1),
                (Int.ofNat (2 * m + 1 + 1 + 1)) * (Sf as).1 + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sf as).2.1 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Sf as).2.2 + -(Sf as).1)

/-- **Every nondegenerate diagonal quadratic form over 𝔽_p**: #{Σ a_i x_i² = c} = A + Bχ(c) (c ≠ 0), C (c = 0). -/
theorem diag_form (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ as : List (Zp (2 * m + 1 + 1)), (∀ a, memL a as → a ≠ (ring (2 * m + 1 + 1)).zero) →
    (∀ c, c ≠ (ring (2 * m + 1 + 1)).zero → Nf m as c = (Sf m as).1 + (Sf m as).2.1 * chi m c) ∧ Nf m as (ring (2 * m + 1 + 1)).zero = (Sf m as).2.2
  | [], _ => by
    constructor
    · intro c hc; show delta LibInt.intR c (ring (2 * m + 1 + 1)).zero = 0 + 0 * chi m c; rw [show delta LibInt.intR c (ring (2 * m + 1 + 1)).zero = 0 from ite_neg' _ _ hc]; lib_int
    · show delta LibInt.intR (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero = 1; unfold delta; exact ite_pos' _ _ rfl
  | a :: as, h => by
    have ih := diag_form hpr as (fun b hb => h b (Or.inr hb))
    have st := step_a m hpr a (h a (Or.inl rfl)) as _ _ _ ih.1 ih.2
    exact st

/-! ## closed forms (Gauss–Lebesgue–Jordan) -/

theorem Sq_succ (k : Nat) : Sq m (k + 1) = ((Int.ofNat (2 * m + 1 + 1 + 1)) * (Sq m k).1 + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sq m k).2.1) + (Sq m k).2.2 + -(Sq m k).1, (Sq m k).2.2 + -(Sq m k).1,
    (Int.ofNat (2 * m + 1 + 1 + 1)) * (Sq m k).1 + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sq m k).2.1 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Sq m k).2.2 + -(Sq m k).1) := rfl

theorem ee (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = 1 := by
  rcases e_val m hpr with h | h <;> rw [h] <;> rfl

/-- With Q = p^j and E = χ(−1)^j:  Sq(2j+1) = (Q², EQ, Q²),  Sq(2j+2) = (Q²p − Eχ(−1)Q, 0, Q²p + Eχ(−1)(Qp − Q)). -/
theorem closed (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : ∀ j : Nat,
    Sq m (2 * j + 1) = (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j, pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j, pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j) ∧
    Sq m (2 * j + 2) = (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j), 0,
      pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j)))
  | 0 => by
    have h1 : Sq m (2 * 0 + 1) = (1, 1, 1) := by
      show Sq m (0 + 1) = _; rw [Sq_succ]; show ((Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + 1 + -0, 1 + -0, (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + 1 + -0) = _
      apply Prod.ext; · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + 1 + -0 = 1; lib_int
      apply Prod.ext; · show (1 : Int) + -0 = 1; lib_int
      · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + 1 + -0 = 1; lib_int
    refine ⟨by rw [h1]; show ((1 : Int), (1 : Int), (1 : Int)) = (1 * 1, 1 * 1, 1 * 1); rfl, ?_⟩
    show Sq m (2 * 0 + 1 + 1) = _
    rw [Sq_succ, h1]
    show _ = (1 * 1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(1 * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 1), 0, 1 * 1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + 1 * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + -1))
    apply Prod.ext; · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 1 + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 1) + 1 + -1 = 1 * 1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(1 * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 1); lib_int
    apply Prod.ext; · show (1 : Int) + -1 = 0; rfl
    · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 1 + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 1 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + 1 + -1 = 1 * 1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + 1 * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (1 * (Int.ofNat (2 * m + 1 + 1 + 1)) + -1); lib_int
  | j + 1 => by
    have ih := closed hpr j
    have he := ee m hpr
    have hQ : pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) (j + 1) = pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) := rfl
    have hE : pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (j + 1) = pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := rfl
    rw [hQ, hE]
    generalize pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j = Q at ih ⊢
    generalize pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j = E at ih ⊢
    have odd : Sq m (2 * (j + 1) + 1) = (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))), E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))), Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by lib_nat, Sq_succ, ih.2]
      apply Prod.ext; · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * Q)) + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * Q)) = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))); lib_int
      apply Prod.ext; · show (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * Q)) = E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))); lib_int
      · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * Q)) + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * Q)) = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))); lib_int
    refine ⟨odd, ?_⟩
    rw [show 2 * (j + 1) + 2 = (2 * (j + 1) + 1) + 1 by lib_nat, Sq_succ, odd]
    apply Prod.ext
    · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) + -((chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))))) + Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))) + -(Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))) * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))))
      lib_int
    apply Prod.ext
    · show Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))) + -(Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) = 0; lib_int
    · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) + (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))) * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))) + -(Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))))
        = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1))) * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(Q * (Int.ofNat (2 * m + 1 + 1 + 1))))
      lib_int

/-! ## closed forms for every diagonal form -/

def dprod : List (Zp (2 * m + 1 + 1)) → Int
  | [] => 1
  | a :: as => chi m a * dprod as

theorem Sf_cons (a : Zp (2 * m + 1 + 1)) (as : List (Zp (2 * m + 1 + 1))) : Sf m (a :: as) =
    ((Int.ofNat (2 * m + 1 + 1 + 1)) * (Sf m as).1 + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sf m as).2.1) + (Sf m as).2.2 + -(Sf m as).1, chi m a * ((Sf m as).2.2 + -(Sf m as).1),
     (Int.ofNat (2 * m + 1 + 1 + 1)) * (Sf m as).1 + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (Sf m as).2.1 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Sf m as).2.2 + -(Sf m as).1) := rfl

/-- **Closed forms for Σ a_i x_i²** with d = Π (a_i/p): length 2j+1 gives (p^{2j}, e^j d p^j, p^{2j}); length 2j+2 gives
    (p^{2j+1} − e^{j+1} d p^j, 0, p^{2j+1} + e^{j+1} d (p^{j+1} − p^j)). -/
theorem form_closed : ∀ as : List (Zp (2 * m + 1 + 1)),
    (∀ j, as.length = 2 * j + 1 → Sf m as = (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j, pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * dprod m as * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j, pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j)) ∧
    (∀ j, as.length = 2 * j + 2 → Sf m as = (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * dprod m as * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j), 0,
      pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * dprod m as * (pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j))))
  | [] => ⟨fun j h => Nat.noConfusion h, fun j h => Nat.noConfusion h⟩
  | a :: as => by
    have ih := form_closed as
    constructor
    · intro j hj
      have hl : as.length = 2 * j := Nat.succ.inj hj
      cases j with
      | zero =>
        have he : as = [] := by
          cases as with
          | nil => rfl
          | cons b bs => exact Nat.noConfusion hl
        rw [he]
        show Sf m [a] = _
        rw [Sf_cons]
        show ((Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + 1 + -0, chi m a * (1 + -0), (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + 1 + -0) = (1 * 1, 1 * (chi m a * 1) * 1, 1 * 1)
        apply Prod.ext; · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + 1 + -0 = 1 * 1; lib_int
        apply Prod.ext; · show chi m a * (1 + -0) = 1 * (chi m a * 1) * 1; lib_int
        · show (Int.ofNat (2 * m + 1 + 1 + 1)) * 0 + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + 1 + -0 = 1 * 1; lib_int
      | succ i =>
        have h2 := ih.2 i (by rw [hl]; lib_nat)
        rw [Sf_cons, h2]
        have hQ : pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) (i + 1) = pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) i * (Int.ofNat (2 * m + 1 + 1 + 1)) := rfl
        have hE : pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (i + 1) = pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) i * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) := rfl
        rw [hQ, hE, show dprod m (a :: as) = chi m a * dprod m as from rfl]
        generalize pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) i = Q
        generalize pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) i = E
        generalize dprod m as = d
        apply Prod.ext
        · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * Q)) + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0) + (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * Q)) = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))
          lib_int
        apply Prod.ext
        · show chi m a * ((Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * Q))) = E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m a * d) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))
          lib_int
        · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * Q)) + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * 0 * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + (Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q)) + -(Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * d * Q)) = Q * (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)))
          lib_int
    · intro j hj
      have h1 := ih.1 j (Nat.succ.inj hj)
      rw [Sf_cons, h1, show dprod m (a :: as) = chi m a * dprod m as from rfl]
      generalize pw LibInt.intR (Int.ofNat (2 * m + 1 + 1 + 1)) j = Q
      generalize pw LibInt.intR (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) j = E
      generalize dprod m as = d
      apply Prod.ext
      · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q) + -(chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (E * d * Q)) + Q * Q + -(Q * Q) = Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -(E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m a * d) * Q); lib_int
      apply Prod.ext
      · show chi m a * (Q * Q + -(Q * Q)) = 0; lib_int
      · show (Int.ofNat (2 * m + 1 + 1 + 1)) * (Q * Q) + chi m a * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (E * d * Q) * ((Int.ofNat (2 * m + 1 + 1 + 1)) + -1) + Q * Q + -(Q * Q) = Q * Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + E * (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) * (chi m a * d) * (Q * (Int.ofNat (2 * m + 1 + 1 + 1)) + -Q); lib_int

end QuadDiagonal
#print axioms QuadDiagonal.sI_add
#print axioms QuadDiagonal.sI_mul
#print axioms QuadDiagonal.sI_mulr
#print axioms QuadDiagonal.zsum
#print axioms QuadDiagonal.sq_root
#print axioms QuadDiagonal.two_ne
#print axioms QuadDiagonal.nozd'
#print axioms QuadDiagonal.two_roots
#print axioms QuadDiagonal.sq_count
#print axioms QuadDiagonal.hcomp
#print axioms QuadDiagonal.conv
#print axioms QuadDiagonal.e_val
#print axioms QuadDiagonal.T1
#print axioms QuadDiagonal.S0
#print axioms QuadDiagonal.S1
#print axioms QuadDiagonal.S2
#print axioms QuadDiagonal.sqchi
#print axioms QuadDiagonal.S3
#print axioms QuadDiagonal.Psum
#print axioms QuadDiagonal.step
#print axioms QuadDiagonal.quad_diagonal
#print axioms QuadDiagonal.chi_sq_val
#print axioms QuadDiagonal.conv_a
#print axioms QuadDiagonal.step_a
#print axioms QuadDiagonal.diag_form
#print axioms QuadDiagonal.Sq_succ
#print axioms QuadDiagonal.ee
#print axioms QuadDiagonal.closed
#print axioms QuadDiagonal.Sf_cons
#print axioms QuadDiagonal.form_closed
