/-
  lib/Order.lean — T46 공용 라이브러리, 주기 12: 원소의 위수 (agent1: (ℤ/p)^× 의 위수, 순환성, ℚ(ζ_N) 에 쓰려고).

  가환 모노이드는 LibSemi.CSemi 의 곱셈 부분 (+ 는 쓰지 않는다; 예: LibMod.znR k 를 LibSum.toSemi 로 넘긴 것).
  거듭제곱 LibSemi.pw K a n (pw a (n+1) = pw a n · a).
    pw_add, pw_mul, mul_pw, one_pw       지수 법칙
    IsOrd K a k                          k > 0, a^k = 1, 0 < j < k 이면 a^j ≠ 1
    ord_dvd                              IsOrd a k → (a^m = 1 ↔ k ∣ m)
    ord_unique                           위수는 하나
    ord_exists                           (같음을 판정할 수 있으면) a^N = 1, N > 0 → 위수가 있다
    ord_mul_coprime                      IsOrd a m, IsOrd b n, m n 서로소 → IsOrd (ab) (mn)
  나눗셈은 LibMod (md, dv), 서로소는 LibGcd (gauss, coprime_mul_dvd).

  Lean 4 코어, 손증명, 공리 없음.
-/
import W2.lib.ModN
import W2.lib.Gcd
import W2.lib.Sum

namespace LibOrd
open LibSemi

variable {R : Type} (K : CSemi R)

/-! ## 지수 법칙 -/

theorem one_pw : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [one_pw n, K.one_mul]

theorem pw_add (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => (mul_one' K _).symm
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_add a m n, K.mul_assoc]

theorem pw_mul (a : R) (m : Nat) : ∀ n, pw K a (m * n) = pw K (pw K a m) n
  | 0 => rfl
  | n + 1 => by
    show pw K a (m * n + m) = K.mul (pw K (pw K a m) n) (pw K a m)
    rw [pw_add, pw_mul a m n]

theorem mul_pw (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => (K.one_mul _).symm
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [mul_pw a b n, K.mul_assoc, K.mul_assoc, mul_left_comm' K a (pw K b n) b]

/-! ## 위수 -/

def IsOrd (a : R) (k : Nat) : Prop :=
  0 < k ∧ pw K a k = K.one ∧ ∀ j, 0 < j → j < k → pw K a j ≠ K.one

theorem pos_of_ne_zero : ∀ {r : Nat}, r ≠ 0 → 0 < r
  | 0, h => absurd rfl h
  | _ + 1, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- **위수는 지수를 나눈다.** -/
theorem ord_dvd {a : R} {k : Nat} (h : IsOrd K a k) (m : Nat) : pw K a m = K.one ↔ k ∣ m := by
  constructor
  · intro hm
    apply LibMod.dvd_of_md_zero
    have e : pw K a m = pw K a (LibMod.md k m) := by
      conv => lhs; rw [LibMod.spec k m]
      rw [pw_add, pw_mul, h.2.1, one_pw, K.one_mul]
    cases hr : LibMod.md k m with
    | zero => rfl
    | succ r =>
      rw [hr] at e
      exact absurd (e.symm.trans hm) (h.2.2 (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
        (hr ▸ LibMod.md_lt h.1 m))
  · intro ⟨c, hc⟩
    rw [hc, pw_mul, h.2.1, one_pw]

theorem le_of_dvd' {k j : Nat} (hj : 0 < j) (h : k ∣ j) : k ≤ j := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero => rw [hc] at hj; exact absurd hj (Nat.lt_irrefl 0)
  | succ c => rw [hc, show k * (c + 1) = c * k + k by lib_nat]; exact LibMod.le_add_l k _

/-- **위수는 하나.** -/
theorem ord_unique {a : R} {k k' : Nat} (h : IsOrd K a k) (h' : IsOrd K a k') : k = k' :=
  Nat.le_antisymm (le_of_dvd' h'.1 ((ord_dvd K h k').1 h'.2.1)) (le_of_dvd' h.1 ((ord_dvd K h' k).1 h.2.1))

/-! ## 존재 -/

section Exist
variable [DecidableEq R]

/-- 1 ≤ j ≤ N 중에 a^j = 1 인 것이 있는가. -/
def hit (a : R) : Nat → Bool
  | 0 => false
  | j + 1 => hit a j || decide (pw K a (j + 1) = K.one)

theorem hit_false {a : R} : ∀ {N}, hit K a N = false → ∀ j, 0 < j → j ≤ N → pw K a j ≠ K.one
  | 0, _, _, hj, hjN => absurd (Nat.lt_of_lt_of_le hj hjN) (Nat.lt_irrefl 0)
  | N + 1, h, j, hj, hjN => by
    have h' : (hit K a N || decide (pw K a (N + 1) = K.one)) = false := h
    cases h1 : hit K a N with
    | true => rw [h1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [h1] at h'
      cases Nat.lt_or_ge j (N + 1) with
      | inl hlt => exact hit_false h1 j hj (Nat.le_of_lt_succ hlt)
      | inr hge =>
        rw [Nat.le_antisymm hjN hge]
        intro e; rw [show decide (pw K a (N + 1) = K.one) = true from decide_eq_true e] at h'
        exact Bool.noConfusion h'

theorem ord_of_le {a : R} : ∀ N j, 0 < j → j ≤ N → pw K a j = K.one → ∃ k, IsOrd K a k
  | 0, _, hj, hjN, _ => absurd (Nat.lt_of_lt_of_le hj hjN) (Nat.lt_irrefl 0)
  | N + 1, j, hj, hjN, hpj => by
    cases h1 : hit K a N with
    | true =>
      -- 더 작은 지수가 있다: 그것으로 귀납
      have : ∃ i, 0 < i ∧ i ≤ N ∧ pw K a i = K.one := by
        clear hjN hpj hj j
        induction N with
        | zero => exact Bool.noConfusion h1
        | succ N ih =>
          have h1' : (hit K a N || decide (pw K a (N + 1) = K.one)) = true := h1
          cases h2 : hit K a N with
          | true => obtain ⟨i, hi, hiN, hpi⟩ := ih h2; exact ⟨i, hi, Nat.le.step hiN, hpi⟩
          | false =>
            rw [h2] at h1'
            exact ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), Nat.le.refl, of_decide_eq_true h1'⟩
      obtain ⟨i, hi, hiN, hpi⟩ := this
      exact ord_of_le N i hi hiN hpi
    | false =>
      have hj' : j = N + 1 := by
        cases Nat.lt_or_ge j (N + 1) with
        | inl hlt => exact absurd hpj (hit_false K h1 j hj (Nat.le_of_lt_succ hlt))
        | inr hge => exact Nat.le_antisymm hjN hge
      rw [hj'] at hpj
      exact ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), hpj,
        fun i hi hiN => hit_false K h1 i hi (Nat.le_of_lt_succ hiN)⟩

/-- **위수의 존재.** -/
theorem ord_exists {a : R} {N : Nat} (hN : 0 < N) (h : pw K a N = K.one) : ∃ k, IsOrd K a k :=
  ord_of_le K N N hN Nat.le.refl h

end Exist

/-! ## 서로소 위수의 곱 -/

theorem pos_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) : 0 < m * n := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m' => cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n' =>
      rw [show (m' + 1) * (n' + 1) = (m' * n' + m' + n') + 1 by lib_nat]
      exact Nat.succ_le_succ (Nat.zero_le _)

/-- (ab)^j = 1 이면 a^(j n) = 1 (b^n = 1). -/
theorem kill_right {a b : R} {n j : Nat} (hbn : pw K b n = K.one) (h : pw K (K.mul a b) j = K.one) :
    pw K a (j * n) = K.one := by
  have e1 : pw K (K.mul a b) (j * n) = K.one := by rw [pw_mul, h, one_pw]
  have e2 : pw K b (j * n) = K.one := by rw [show j * n = n * j by lib_nat, pw_mul, hbn, one_pw]
  rw [mul_pw, e2, mul_one'] at e1
  exact e1

/-- **서로소 위수의 곱.** IsOrd a m, IsOrd b n, gcd(m, n) = 1 ⇒ IsOrd (ab) (mn). -/
theorem ord_mul_coprime {a b : R} {m n : Nat} (ha : IsOrd K a m) (hb : IsOrd K b n)
    (hc : ∀ d, d ∣ m → d ∣ n → d = 1) : IsOrd K (K.mul a b) (m * n) := by
  refine ⟨pos_mul ha.1 hb.1, ?_, ?_⟩
  · rw [mul_pw, pw_mul, ha.2.1, one_pw, show m * n = n * m by lib_nat, pw_mul, hb.2.1, one_pw, K.one_mul]
  · intro j hj hjmn hab
    have hm : m ∣ j := LibGcd.gauss hc ((ord_dvd K ha _).1 (kill_right K hb.2.1 hab))
    have hab' : pw K (K.mul b a) j = K.one := by rw [K.mul_comm]; exact hab
    have hn : n ∣ j := LibGcd.gauss (fun d d1 d2 => hc d d2 d1) ((ord_dvd K hb _).1 (kill_right K ha.2.1 hab'))
    exact absurd (le_of_dvd' hj (LibGcd.coprime_mul_dvd hc hm hn)) (fun hle => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hjmn))

/-- 시험: ℤ/7 에서 2³ = 1, 3⁶ = 1. -/
example : (pw (LibSum.toSemi (LibMod.znR 6)) (LibMod.mk 6 2) 3).val = 1 := rfl
example : (pw (LibSum.toSemi (LibMod.znR 6)) (LibMod.mk 6 3) 6).val = 1 := rfl

end LibOrd

#print axioms LibOrd.pw_mul
#print axioms LibOrd.ord_dvd
#print axioms LibOrd.ord_unique
#print axioms LibOrd.ord_exists
#print axioms LibOrd.ord_mul_coprime
