/-
  lib/RatBase.lean — T46 shared library, cycle 73: reduced-fraction normal form of ℚ (on the way to agent3's request for the reals).

    Q                         reduced fraction (num : Int, den : Nat, den > 0, |num| and den coprime)
    absM                      |x · d| = |x| · d                         (own definition absN, not using Int.natAbs)
    red_unique                for reduced (a, b), (c, d), a·d = c·b ⇒ a = c ∧ b = d     (Gauss + integer cancellation)
    normQ n d                 the reduced fraction n/d divided by the gcd (d > 0)
    normQ_cross               the (num, den) of normQ n d satisfy n·den = num·d
    normQ_eq_iff              normQ n d = normQ m e ↔ n·e = m·d
  Next cycle: define addition, multiplication, sign via normQ and prove the laws by cross-multiplication + lib_int.

  Lean 4 core only, proofs by hand, no axioms.

  (totality copy: normQ_eq_iff writes normQ n d hd / normQ m e he out instead of `let`, for the older lib_int
  of this repository, which does not zeta-reduce.)
-/
import W1.lib.GcdFun
import W1.lib.IntRing
import W1.lib.Order
import W1.lib.Burnside

namespace LibRat
open LibInt LibMod LibGcdF

/-- Own absolute value (natural number). -/
def absN : Int → Nat
  | .ofNat a => a
  | .negSucc a => a + 1

def Cop (a b : Nat) : Prop := ∀ e, e ∣ a → e ∣ b → e = 1

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  red : Cop (absN num) den

theorem absN_negOfNat : ∀ k, absN (Int.negOfNat k) = k
  | 0 => rfl
  | _ + 1 => rfl

/-- |x · d| = |x| · d. -/
theorem absM (x : Int) (d : Nat) : absN (x * Int.ofNat d) = absN x * d := by
  cases x with
  | ofNat a => rfl
  | negSucc a => show absN (Int.negOfNat ((a + 1) * d)) = (a + 1) * d; exact absN_negOfNat _

theorem nat_pos_of_ne {d : Nat} (h : 0 < d) : Int.ofNat d ≠ 0 := by
  intro e
  have : d = 0 := Int.ofNat.inj e
  rw [this] at h; exact Nat.lt_irrefl 0 h

/-- **Uniqueness of reduced fractions.** -/
theorem red_unique (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) (ra : Cop (absN a) b) (rc : Cop (absN c) d)
    (h : a * Int.ofNat d = c * Int.ofNat b) : a = c ∧ b = d := by
  have hn : absN a * d = absN c * b := by rw [← absM, ← absM, h]
  -- b ∣ |a| d ⇒ b ∣ d (coprime), d ∣ |c| b ⇒ d ∣ b
  have bd : b ∣ d := LibGcd.gauss (n := absN a) (fun e e1 e2 => ra e e2 e1)
    ⟨absN c, by rw [show d * absN a = absN a * d by lib_nat, hn]; lib_nat⟩
  have db : d ∣ b := LibGcd.gauss (n := absN c) (fun e e1 e2 => rc e e2 e1)
    ⟨absN a, by rw [show b * absN c = absN c * b by lib_nat, ← hn]; lib_nat⟩
  have hbd : b = d := Nat.le_antisymm (LibOrd.le_of_dvd' hd bd) (LibOrd.le_of_dvd' hb db)
  refine ⟨?_, hbd⟩
  rw [hbd] at h
  -- a·d = c·d, d ≠ 0 ⇒ a = c
  have z : (a - c) * Int.ofNat d = 0 := by
    have : (a - c) * Int.ofNat d = a * Int.ofNat d - c * Int.ofNat d := by lib_int
    rw [this, h]; lib_int
  cases int_noZD _ _ z with
  | inl h0 =>
    calc a = (a - c) + c := by lib_int
      _ = 0 + c := by rw [h0]; rfl
      _ = c := by lib_int
  | inr h0 => exact absurd h0 (nat_pos_of_ne hd)

/-! ## Normalization -/

/-- Divide an integer by a natural number g (used when it divides exactly). -/
def divI (n : Int) (g : Nat) : Int :=
  match n with
  | .ofNat a => Int.ofNat (dv g a)
  | .negSucc a => - Int.ofNat (dv g (a + 1))

theorem dvd_spec {g a : Nat} (hg : 0 < g) (h : g ∣ a) : a = dv g a * g := by
  have hs := spec g a
  rw [md_zero_of_dvd hg h] at hs
  rw [show dv g a * g = g * dv g a + 0 by lib_nat]; exact hs

theorem divI_mul (n : Int) (g : Nat) (hg0 : 0 < g) (hg : g ∣ absN n) : n = divI n g * Int.ofNat g := by
  cases n with
  | ofNat a =>
    show Int.ofNat a = Int.ofNat (dv g a) * Int.ofNat g
    show Int.ofNat a = Int.ofNat (dv g a * g)
    have e := dvd_spec hg0 (show g ∣ a from hg)
    rw [← e]
  | negSucc a =>
    have e := dvd_spec hg0 (show g ∣ a + 1 from hg)
    show Int.negSucc a = -Int.ofNat (dv g (a + 1)) * Int.ofNat g
    have : Int.negSucc a = -Int.ofNat (a + 1) := rfl
    rw [this]
    have e' : Int.ofNat (a + 1) = Int.ofNat (dv g (a + 1)) * Int.ofNat g := by
      show Int.ofNat (a + 1) = Int.ofNat (dv g (a + 1) * g); rw [← e]
    rw [e']; lib_int

theorem absN_divI (n : Int) (g : Nat) (hg0 : 0 < g) (hg : g ∣ absN n) : absN (divI n g) = dv g (absN n) := by
  cases n with
  | ofNat a => rfl
  | negSucc a =>
    show absN (-Int.ofNat (dv g (a + 1))) = dv g (a + 1)
    cases h : dv g (a + 1) with
    | zero =>
      have e := dvd_spec hg0 (show g ∣ a + 1 from hg)
      rw [h, FTAChain.nzero_mul] at e; exact Nat.noConfusion e
    | succ k => rfl

/-- **Normalization.** -/
def normQ (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := gcd (absN n) d
  have hg0 : 0 < g := gcd_pos hd
  { num := divI n g
    den := dv g d
    den_pos := by
      cases h : dv g d with
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      | zero =>
        have e := dvd_spec hg0 (gcd_dvd_right (absN n) d)
        rw [h, FTAChain.nzero_mul] at e; rw [e] at hd; exact absurd hd (Nat.lt_irrefl 0)
    red := by
      intro e e1 e2
      rw [absN_divI n g hg0 (gcd_dvd_left _ _)] at e1
      -- e·g ∣ |n|, e·g ∣ d ⇒ e·g ∣ g ⇒ e = 1
      obtain ⟨x, hx⟩ := e1
      obtain ⟨y, hy⟩ := e2
      have hn := dvd_spec hg0 (gcd_dvd_left (absN n) d)
      have hdd := dvd_spec hg0 (gcd_dvd_right (absN n) d)
      have h1 : e * g ∣ absN n := ⟨x, by rw [hn, hx]; lib_nat⟩
      have h2 : e * g ∣ d := ⟨y, by rw [hdd, hy]; lib_nat⟩
      obtain ⟨z, hz⟩ := dvd_gcd h1 h2
      -- g = e g z ⇒ 1 = e z ⇒ e = 1
      have : 1 * g = (e * z) * g := by
        show 1 * gcd (absN n) d = (e * z) * gcd (absN n) d
        rw [show (e * z) * gcd (absN n) d = e * gcd (absN n) d * z by lib_nat, ← hz]; lib_nat
      have ez := LibBurnside.nat_cancel hg0 1 (e * z) this
      exact (LibGcd.dvd_one' ⟨z, ez⟩) }

/-- Numerator · denominator of normQ n d: n·den = num·d. -/
theorem normQ_cross (n : Int) (d : Nat) (hd : 0 < d) :
    n * Int.ofNat (normQ n d hd).den = (normQ n d hd).num * Int.ofNat d := by
  let g := gcd (absN n) d
  have hg0 : 0 < g := gcd_pos hd
  show n * Int.ofNat (dv g d) = divI n g * Int.ofNat d
  have e1 := divI_mul n g hg0 (gcd_dvd_left _ _)
  have e2 : Int.ofNat d = Int.ofNat (dv g d) * Int.ofNat g := by
    show Int.ofNat d = Int.ofNat (dv g d * g); rw [← dvd_spec hg0 (gcd_dvd_right (absN n) d)]
  conv => lhs; rw [e1]
  rw [e2]; lib_int

theorem Q_ext {x y : Q} (h1 : x.num = y.num) (h2 : x.den = y.den) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

/-- **Deciding equality.** normQ n d = normQ m e ↔ n e = m d. -/
theorem normQ_eq_iff (n m : Int) (d e : Nat) (hd : 0 < d) (he : 0 < e) :
    normQ n d hd = normQ m e he ↔ n * Int.ofNat e = m * Int.ofNat d := by
  have cx := normQ_cross n d hd
  have cy := normQ_cross m e he
  have dxpos := (normQ n d hd).den_pos
  have dypos := (normQ m e he).den_pos
  constructor
  · intro h
    -- n·dx = nx·d, m·dy = ny·e, nx = ny, dx = dy
    have hn : (normQ n d hd).num = (normQ m e he).num := congrArg Q.num h
    have hdn : (normQ n d hd).den = (normQ m e he).den := congrArg Q.den h
    have z : (n * Int.ofNat e - m * Int.ofNat d) * Int.ofNat (normQ n d hd).den = 0 := by
      have : (n * Int.ofNat e - m * Int.ofNat d) * Int.ofNat (normQ n d hd).den
          = (n * Int.ofNat (normQ n d hd).den) * Int.ofNat e - m * Int.ofNat d * Int.ofNat (normQ n d hd).den := by lib_int
      rw [this, cx]
      rw [show m * Int.ofNat d * Int.ofNat (normQ n d hd).den = (m * Int.ofNat (normQ m e he).den) * Int.ofNat d by rw [hdn]; lib_int, cy, hn]
      lib_int
    cases int_noZD _ _ z with
    | inl h0 =>
      calc n * Int.ofNat e = (n * Int.ofNat e - m * Int.ofNat d) + m * Int.ofNat d := by lib_int
        _ = 0 + m * Int.ofNat d := by rw [h0]; rfl
        _ = m * Int.ofNat d := by lib_int
    | inr h0 => exact absurd h0 (nat_pos_of_ne dxpos)
  · intro h
    -- nx·dy·(d e) = ny·dx·(d e) ⇒ nx·dy = ny·dx
    have key : ((normQ n d hd).num * Int.ofNat (normQ m e he).den - (normQ m e he).num * Int.ofNat (normQ n d hd).den) * (Int.ofNat d * Int.ofNat e) = 0 := by
      have : ((normQ n d hd).num * Int.ofNat (normQ m e he).den - (normQ m e he).num * Int.ofNat (normQ n d hd).den) * (Int.ofNat d * Int.ofNat e)
          = ((normQ n d hd).num * Int.ofNat d) * (Int.ofNat (normQ m e he).den * Int.ofNat e) - ((normQ m e he).num * Int.ofNat e) * (Int.ofNat (normQ n d hd).den * Int.ofNat d) := by
        lib_int
      rw [this, ← cx, ← cy]
      have : n * Int.ofNat (normQ n d hd).den * (Int.ofNat (normQ m e he).den * Int.ofNat e) - m * Int.ofNat (normQ m e he).den * (Int.ofNat (normQ n d hd).den * Int.ofNat d)
          = (n * Int.ofNat e - m * Int.ofNat d) * (Int.ofNat (normQ n d hd).den * Int.ofNat (normQ m e he).den) := by lib_int
      rw [this, show n * Int.ofNat e - m * Int.ofNat d = 0 by rw [h]; lib_int]; lib_int
    have de0 : Int.ofNat d * Int.ofNat e ≠ 0 := by
      intro h0
      cases int_noZD _ _ h0 with
      | inl h1 => exact nat_pos_of_ne hd h1
      | inr h1 => exact nat_pos_of_ne he h1
    cases int_noZD _ _ key with
    | inr h0 => exact absurd h0 de0
    | inl h0 =>
      have hx : (normQ n d hd).num * Int.ofNat (normQ m e he).den = (normQ m e he).num * Int.ofNat (normQ n d hd).den := by
        calc (normQ n d hd).num * Int.ofNat (normQ m e he).den = ((normQ n d hd).num * Int.ofNat (normQ m e he).den - (normQ m e he).num * Int.ofNat (normQ n d hd).den) + (normQ m e he).num * Int.ofNat (normQ n d hd).den := by lib_int
          _ = 0 + (normQ m e he).num * Int.ofNat (normQ n d hd).den := by rw [h0]; rfl
          _ = (normQ m e he).num * Int.ofNat (normQ n d hd).den := by lib_int
      have ⟨u1, u2⟩ := red_unique (normQ n d hd).num (normQ m e he).num (normQ n d hd).den (normQ m e he).den dxpos dypos (normQ n d hd).red (normQ m e he).red hx
      exact Q_ext u1 u2

end LibRat

#print axioms LibRat.red_unique
#print axioms LibRat.normQ
#print axioms LibRat.normQ_cross
#print axioms LibRat.normQ_eq_iff
