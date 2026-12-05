/-
  lib/GcdFun.lean — T46 공용 라이브러리, 주기 72: 계산되는 최대공약수 함수 (ℚ 정규형의 첫 단계).

  LibGcd 의 베주는 존재 명제뿐이다. 여기서는 유클리드 호제법을 나머지 LibMod.md 와 연료로 구조 재귀:
    gcdF a b                 연료 a + b + 1 의 유클리드
    gcd_dvd_left/right       gcd ∣ a, gcd ∣ b
    dvd_gcd                  d ∣ a, d ∣ b ⇒ d ∣ gcd
    gcd_pos                  a > 0 또는 b > 0 ⇒ gcd > 0
  (agent3 의 실수 요청: Eq 기반 CRing 인 실수는 몫 (Quot.sound, 공리) 없이 만들 수 없다. 길은
   ℚ 를 기약분수 정규형으로 Eq 기반 순서체로 (이 파일이 시작) → 코시 실수를 동치 관계 위의 환으로. INDEX 참조.)

  Lean 4 코어, 손증명, 공리 없음.
-/
import W2.lib.ModN
import W2.lib.Gcd

namespace LibGcdF
open LibMod

/-- 연료 f 의 유클리드: gcd(a, b) (b = 0 이면 a). -/
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => cond (Nat.beq b 0) a (gcdF f b (md b a))

def gcd (a b : Nat) : Nat := gcdF (a + b + 1) a b

theorem beq_zero_true {b : Nat} (h : Nat.beq b 0 = true) : b = 0 := LibMod.beq_true h

theorem beq_zero_false {b : Nat} (h : Nat.beq b 0 = false) : 0 < b := by
  cases b with
  | zero => exact Bool.noConfusion h
  | succ b => exact Nat.succ_le_succ (Nat.zero_le b)

/-- 연료가 충분하면 (b < f) 결과는 공약수이고 모든 공약수가 나눈다. -/
theorem gcdF_spec : ∀ f a b, b < f →
    (gcdF f a b ∣ a ∧ gcdF f a b ∣ b) ∧ (∀ d, d ∣ a → d ∣ b → d ∣ gcdF f a b)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, a, b, hb => by
    show (cond (Nat.beq b 0) a (gcdF f b (md b a)) ∣ a ∧ cond (Nat.beq b 0) a (gcdF f b (md b a)) ∣ b) ∧
      (∀ d, d ∣ a → d ∣ b → d ∣ cond (Nat.beq b 0) a (gcdF f b (md b a)))
    cases h0 : Nat.beq b 0 with
    | true =>
      have := beq_zero_true h0
      subst this
      exact ⟨⟨LibGcd.dvd_refl' a, LibGcd.dvd_zero' a⟩, fun d hd _ => hd⟩
    | false =>
      have bpos := beq_zero_false h0
      have hr : md b a < b := md_lt bpos a
      have hrf : md b a < f := Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hb)
      obtain ⟨⟨h1, h2⟩, h3⟩ := gcdF_spec f b (md b a) hrf
      -- a = b·q + r
      have ha := spec b a
      show (gcdF f b (md b a) ∣ a ∧ gcdF f b (md b a) ∣ b) ∧ (∀ d, d ∣ a → d ∣ b → d ∣ gcdF f b (md b a))
      refine ⟨⟨?_, h1⟩, ?_⟩
      · have hsum : gcdF f b (md b a) ∣ b * dv b a + md b a := LibGcd.dvd_add' (LibGcd.dvd_trans' h1 ⟨dv b a, rfl⟩) h2
        rw [← ha] at hsum; exact hsum
      · intro d hda hdb
        apply h3 d hdb
        obtain ⟨x, hx⟩ := hda
        obtain ⟨y, hy⟩ := hdb
        apply LibGcd.idv_nat
        refine ⟨Int.ofNat x - Int.ofNat y * Int.ofNat (dv b a), ?_⟩
        have e : Int.ofNat a = Int.ofNat b * Int.ofNat (dv b a) + Int.ofNat (md b a) := by
          show Int.ofNat a = Int.ofNat (b * dv b a + md b a); rw [← ha]
        have ea : Int.ofNat a = Int.ofNat d * Int.ofNat x := by show Int.ofNat a = Int.ofNat (d * x); rw [← hx]
        have eb : Int.ofNat b = Int.ofNat d * Int.ofNat y := by show Int.ofNat b = Int.ofNat (d * y); rw [← hy]
        calc Int.ofNat (md b a) = Int.ofNat a - Int.ofNat b * Int.ofNat (dv b a) := by rw [e]; lib_int
          _ = Int.ofNat d * Int.ofNat x - Int.ofNat d * Int.ofNat y * Int.ofNat (dv b a) := by rw [ea, eb]
          _ = Int.ofNat d * (Int.ofNat x - Int.ofNat y * Int.ofNat (dv b a)) := by lib_int

theorem gcd_spec (a b : Nat) : (gcd a b ∣ a ∧ gcd a b ∣ b) ∧ (∀ d, d ∣ a → d ∣ b → d ∣ gcd a b) :=
  gcdF_spec (a + b + 1) a b (Nat.succ_le_succ (LibMod.le_add_l b a))

theorem gcd_dvd_left (a b : Nat) : gcd a b ∣ a := (gcd_spec a b).1.1
theorem gcd_dvd_right (a b : Nat) : gcd a b ∣ b := (gcd_spec a b).1.2
theorem dvd_gcd {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ gcd a b := (gcd_spec a b).2 d ha hb

theorem gcd_pos {a b : Nat} (h : 0 < b) : 0 < gcd a b := by
  cases hg : gcd a b with
  | succ g => exact Nat.succ_le_succ (Nat.zero_le g)
  | zero =>
    have := gcd_dvd_right a b
    rw [hg] at this
    obtain ⟨c, hc⟩ := this
    rw [hc, FTAChain.nzero_mul] at h
    exact absurd h (Nat.lt_irrefl 0)

/-- 시험. -/
example : gcd 12 18 = 6 := rfl
example : gcd 17 5 = 1 := rfl

end LibGcdF

#print axioms LibGcdF.gcdF_spec
#print axioms LibGcdF.gcd_dvd_left
#print axioms LibGcdF.dvd_gcd
#print axioms LibGcdF.gcd_pos
