/-
  lib/ModN.lean — T46 shared library, cycle 11: remainders without axioms and the ring ℤ/n.

  Core `%` lemmas (Nat.mod_eq_sub_mod, add_mod, mod_mod, mod_lt …) use propext or irreducible fuel recursion, so
  the three trees each built remainders on their own (FTAChain.rem, lang/ZMod.md, …: rem_*_congr, md_add, mk_add, 7+ copies).
  Here by structural recursion on a:
    md n a, dv n a        a = n·dv n a + md n a                       (spec)
    md_lt                 0 < n → md n a < n
    md_unique             a = n·q + r, r < n → md n a = r ∧ dv n a = q
    md_of_lt, md_md, md_add, md_mul, md_add_mul (a + n k), md_add_l/r, md_mul_l/r
    md_zero_iff_dvd       0 < n → (md n a = 0 ↔ n ∣ a)
    ZN k                  {r // r < k+1}, and znR k : DetChain.CRing (ZN k)   (ℤ/(k+1), neg a = md (k·a))
  Nat computations by lib_nat.

  Lean 4 core, hand proofs, no axioms.
-/
import W3.lib.IntRing
import W3.DetChain

namespace LibMod

/-! ## Definition and the division identity -/

def md (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) 0 (md n a + 1)

def dv (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => cond (Nat.beq (md n a + 1) n) (dv n a + 1) (dv n a)

theorem beq_true {x y : Nat} : Nat.beq x y = true → x = y := by
  induction x generalizing y with
  | zero => cases y with
    | zero => intro _; rfl
    | succ _ => intro h; exact Bool.noConfusion h
  | succ x ih => cases y with
    | zero => intro h; exact Bool.noConfusion h
    | succ y => intro h; exact congrArg Nat.succ (ih h)

theorem beq_self : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => beq_self x

theorem spec (n : Nat) : ∀ a, a = n * dv n a + md n a
  | 0 => rfl
  | a + 1 => by
    show a + 1 = n * cond (Nat.beq (md n a + 1) n) (dv n a + 1) (dv n a) + cond (Nat.beq (md n a + 1) n) 0 (md n a + 1)
    have ih := spec n a
    cases h : Nat.beq (md n a + 1) n with
    | true =>
      show a + 1 = n * (dv n a + 1) + 0
      have e := beq_true h
      calc a + 1 = n * dv n a + (md n a + 1) := by
            conv => lhs; rw [ih]
            lib_nat
        _ = n * dv n a + n := by rw [e]
        _ = n * (dv n a + 1) + 0 := by lib_nat
    | false =>
      show a + 1 = n * dv n a + (md n a + 1)
      conv => lhs; rw [ih]
      lib_nat

/-! ## Inequality tools (Nat.le is an inductive definition, so no axioms) -/

theorem le_add_l (a : Nat) : ∀ b, a ≤ b + a
  | 0 => by rw [FTAChain.nzero_add]; exact Nat.le.refl
  | b + 1 => by
    rw [show b + 1 + a = (b + a) + 1 by lib_nat]
    exact Nat.le.step (le_add_l a b)

theorem not_lt_self {n : Nat} (h : n < n) : False := Nat.lt_irrefl n h

theorem lt_of_le_ne {a n : Nat} (h : a + 1 ≤ n) (hne : a + 1 ≠ n) : a + 1 < n := by
  cases h with
  | refl => exact absurd rfl hne
  | step h' => exact Nat.succ_le_succ h'

theorem md_lt {n : Nat} (hn : 0 < n) : ∀ a, md n a < n
  | 0 => hn
  | a + 1 => by
    show cond (Nat.beq (md n a + 1) n) 0 (md n a + 1) < n
    cases h : Nat.beq (md n a + 1) n with
    | true => exact hn
    | false =>
      apply lt_of_le_ne (md_lt hn a)
      intro e; rw [e, beq_self] at h; exact Bool.noConfusion h

/-! ## Uniqueness -/

/-- If n q + r ≥ n, then r < n and q > 0 are consistent; here the contradiction is on the side q = 0. -/
theorem ge_of_succ (n q r : Nat) : n ≤ n * (q + 1) + r := by
  rw [show n * (q + 1) + r = (n * q + r) + n by lib_nat]
  exact le_add_l n _

theorem div_unique {n : Nat} : ∀ (q q' r r' : Nat), r < n → r' < n → n * q + r = n * q' + r' → q = q' ∧ r = r'
  | 0, 0, r, r', _, _, h => by
    rw [show n * 0 + r = r by lib_nat, show n * 0 + r' = r' by lib_nat] at h
    exact ⟨rfl, h⟩
  | 0, q' + 1, r, _, hr, _, h => by
    rw [show n * 0 + r = r by lib_nat] at h
    have : n ≤ r := h ▸ ge_of_succ n q' _
    exact (not_lt_self (Nat.lt_of_le_of_lt this hr)).elim
  | q + 1, 0, _, r', _, hr', h => by
    rw [show n * 0 + r' = r' by lib_nat] at h
    have : n ≤ r' := h ▸ ge_of_succ n q _
    exact (not_lt_self (Nat.lt_of_le_of_lt this hr')).elim
  | q + 1, q' + 1, r, r', hr, hr', h => by
    rw [show n * (q + 1) + r = (n * q + r) + n by lib_nat, show n * (q' + 1) + r' = (n * q' + r') + n by lib_nat] at h
    have ⟨e1, e2⟩ := div_unique q q' r r' hr hr' (LibInt.nadd_right_cancel n h)
    exact ⟨congrArg (· + 1) e1, e2⟩

theorem md_unique {n a q r : Nat} (hr : r < n) (h : a = n * q + r) : md n a = r ∧ dv n a = q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have ⟨e1, e2⟩ := div_unique (dv n a) q (md n a) r (md_lt hn a) hr ((spec n a).symm.trans h)
  exact ⟨e2, e1⟩

/-! ## Congruence -/

section
variable {n : Nat} (hn : 0 < n)
include hn

set_option linter.unusedSectionVars false in
theorem md_of_lt {a : Nat} (h : a < n) : md n a = a := (md_unique h (by lib_nat : a = n * 0 + a)).1

theorem md_md (a : Nat) : md n (md n a) = md n a := md_of_lt hn (md_lt hn a)

theorem md_add_mul (a k : Nat) : md n (a + n * k) = md n a := by
  apply (md_unique (md_lt hn a) (q := dv n a + k) _).1
  conv => lhs; rw [spec n a]
  lib_nat

theorem md_add (a b : Nat) : md n (a + b) = md n (md n a + md n b) := by
  apply (md_unique (md_lt hn _) (q := dv n a + dv n b + dv n (md n a + md n b)) _).1
  have hs := spec n (md n a + md n b)
  calc a + b = n * dv n a + md n a + (n * dv n b + md n b) := by
        conv => lhs; rw [spec n a, spec n b]
    _ = n * (dv n a + dv n b) + (md n a + md n b) := by lib_nat
    _ = n * (dv n a + dv n b) + (n * dv n (md n a + md n b) + md n (md n a + md n b)) := by rw [← hs]
    _ = _ := by lib_nat

theorem md_mul (a b : Nat) : md n (a * b) = md n (md n a * md n b) := by
  apply (md_unique (md_lt hn _)
    (q := n * dv n a * dv n b + dv n a * md n b + md n a * dv n b + dv n (md n a * md n b)) _).1
  have hs := spec n (md n a * md n b)
  calc a * b = (n * dv n a + md n a) * (n * dv n b + md n b) := by
        conv => lhs; rw [spec n a, spec n b]
    _ = n * (n * dv n a * dv n b + dv n a * md n b + md n a * dv n b) + md n a * md n b := by lib_nat
    _ = n * (n * dv n a * dv n b + dv n a * md n b + md n a * dv n b)
          + (n * dv n (md n a * md n b) + md n (md n a * md n b)) := by rw [← hs]
    _ = _ := by lib_nat

theorem md_add_l (a b : Nat) : md n (md n a + b) = md n (a + b) := by
  rw [md_add hn (md n a) b, md_md hn, ← md_add hn]

theorem md_add_r (a b : Nat) : md n (a + md n b) = md n (a + b) := by
  rw [md_add hn a (md n b), md_md hn, ← md_add hn]

theorem md_mul_l (a b : Nat) : md n (md n a * b) = md n (a * b) := by
  rw [md_mul hn (md n a) b, md_md hn, ← md_mul hn]

theorem md_mul_r (a b : Nat) : md n (a * md n b) = md n (a * b) := by
  rw [md_mul hn a (md n b), md_md hn, ← md_mul hn]

theorem md_zero_of_dvd {a : Nat} (h : n ∣ a) : md n a = 0 := by
  obtain ⟨c, hc⟩ := h
  exact (md_unique hn (q := c) (by rw [hc]; lib_nat)).1

omit hn in
theorem dvd_of_md_zero {a : Nat} (h : md n a = 0) : n ∣ a :=
  ⟨dv n a, by have := spec n a; rw [h] at this; exact this.trans (by lib_nat)⟩

end

/-! ## The ring ℤ/(k+1) -/

def ZN (k : Nat) := {r : Nat // r < k + 1}

section ZNR
variable (k : Nat)

theorem pos : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)

def mk (a : Nat) : ZN k := ⟨md (k + 1) a, md_lt (pos k) a⟩

theorem ext {x y : ZN k} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem mk_val (x : ZN k) : mk k x.val = x := ext k (md_of_lt (pos k) x.property)

def znR : DetChain.CRing (ZN k) where
  add x y := mk k (x.val + y.val)
  mul x y := mk k (x.val * y.val)
  neg x := mk k (k * x.val)
  zero := mk k 0
  one := mk k 1
  add_assoc x y z := ext k (by
    show md (k + 1) (md (k + 1) (x.val + y.val) + z.val) = md (k + 1) (x.val + md (k + 1) (y.val + z.val))
    rw [md_add_l (pos k), md_add_r (pos k), show x.val + y.val + z.val = x.val + (y.val + z.val) by lib_nat])
  add_comm x y := ext k (by
    show md (k + 1) (x.val + y.val) = md (k + 1) (y.val + x.val)
    rw [show x.val + y.val = y.val + x.val by lib_nat])
  zero_add x := ext k (by
    show md (k + 1) (md (k + 1) 0 + x.val) = x.val
    rw [md_add_l (pos k), show 0 + x.val = x.val by lib_nat, md_of_lt (pos k) x.property])
  add_neg x := ext k (by
    show md (k + 1) (x.val + md (k + 1) (k * x.val)) = md (k + 1) 0
    rw [md_add_r (pos k), show x.val + k * x.val = 0 + (k + 1) * x.val by lib_nat, md_add_mul (pos k)])
  mul_assoc x y z := ext k (by
    show md (k + 1) (md (k + 1) (x.val * y.val) * z.val) = md (k + 1) (x.val * md (k + 1) (y.val * z.val))
    rw [md_mul_l (pos k), md_mul_r (pos k), show x.val * y.val * z.val = x.val * (y.val * z.val) by lib_nat])
  mul_comm x y := ext k (by
    show md (k + 1) (x.val * y.val) = md (k + 1) (y.val * x.val)
    rw [show x.val * y.val = y.val * x.val by lib_nat])
  one_mul x := ext k (by
    show md (k + 1) (md (k + 1) 1 * x.val) = x.val
    rw [md_mul_l (pos k), show 1 * x.val = x.val by lib_nat, md_of_lt (pos k) x.property])
  distrib x y z := ext k (by
    show md (k + 1) (x.val * md (k + 1) (y.val + z.val))
      = md (k + 1) (md (k + 1) (x.val * y.val) + md (k + 1) (x.val * z.val))
    rw [md_mul_r (pos k), md_add_l (pos k), md_add_r (pos k), show x.val * (y.val + z.val) = x.val * y.val + x.val * z.val by lib_nat])

end ZNR

/-! ## Tests -/

example : md 7 30 = 2 := rfl
example : dv 7 30 = 4 := rfl
/-- In ℤ/7, 3 · 5 = 1. -/
example : ((znR 6).mul (mk 6 3) (mk 6 5)).val = 1 := rfl

end LibMod

#print axioms LibMod.spec
#print axioms LibMod.md_unique
#print axioms LibMod.md_add
#print axioms LibMod.md_mul
#print axioms LibMod.md_zero_of_dvd
#print axioms LibMod.dvd_of_md_zero
#print axioms LibMod.znR
