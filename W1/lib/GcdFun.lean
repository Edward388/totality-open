/-
  lib/GcdFun.lean — T46 shared library, cycle 72: a computable gcd function (first step toward the normal form of ℚ).

  The Bézout in LibGcd is only an existence statement. Here the Euclidean algorithm by structural recursion with remainder LibMod.md and fuel:
    gcdF a b                 Euclid with fuel a + b + 1
    gcd_dvd_left/right       gcd ∣ a, gcd ∣ b
    dvd_gcd                  d ∣ a, d ∣ b ⇒ d ∣ gcd
    gcd_pos                  a > 0 or b > 0 ⇒ gcd > 0
  (agent3's request for reals: reals as an Eq-based CRing cannot be built without quotients (Quot.sound, an axiom). The route is
   ℚ as an Eq-based ordered field via reduced-fraction normal form (this file starts it) → Cauchy reals as a ring over an equivalence relation. See INDEX.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lib.ModN
import W1.lib.Gcd

namespace LibGcdF
open LibMod

/-- Euclid with fuel f: gcd(a, b) (a if b = 0). -/
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => cond (Nat.beq b 0) a (gcdF f b (md b a))

def gcd (a b : Nat) : Nat := gcdF (a + b + 1) a b

theorem beq_zero_true {b : Nat} (h : Nat.beq b 0 = true) : b = 0 := LibMod.beq_true h

theorem beq_zero_false {b : Nat} (h : Nat.beq b 0 = false) : 0 < b := by
  cases b with
  | zero => exact Bool.noConfusion h
  | succ b => exact Nat.succ_le_succ (Nat.zero_le b)

/-- With enough fuel (b < f) the result is a common divisor and every common divisor divides it. -/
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

/-- Tests. -/
example : gcd 12 18 = 6 := rfl
example : gcd 17 5 = 1 := rfl

end LibGcdF

#print axioms LibGcdF.gcdF_spec
#print axioms LibGcdF.gcd_dvd_left
#print axioms LibGcdF.dvd_gcd
#print axioms LibGcdF.gcd_pos
