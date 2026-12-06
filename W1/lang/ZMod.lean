/-
  lang/ZMod — T43, cycle 10: ℤ/p built without subtraction, as a commutative ring.

  Reduction mod p (p = m + 1 ≥ 1) by successor recursion — no subtraction, no division:
      md 0 = 0,   md (a + 1) = if md a + 1 = p then 0 else md a + 1.
    md_lt        md a < p
    md_add_p     md (a + p) = md a
    md_idem      md (md a) = md a
    md_add       md (a + b) = md (md a + b)
    md_mul       md (a * b) = md (md a * b)
    ring         ℤ/p on {a // a < p} as a commutative ring (negation x ↦ m·x, no subtraction)
    char_p       p · 1 = 0
    every_elem   every element is n · 1 for n = its value
    fermat       p prime: x^p = x for every x (from Frobenius.frob_add by induction on n · 1)
    nozd         no zero divisors (Euclid's lemma, FTAChain.euclid_core)
    unit_pow     x ≠ 0 ⇒ x^(p−1) = 1;   inv_exists: x^(p−2) · x = 1 — ℤ/p is a field
  The input for orders of residues and prime witnesses in residue classes.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.FTAChain
import W1.lang.Frobenius

namespace ZMod

open FTAChain

variable (m : Nat)

/-- Reduction modulo `p = m + 1`. -/
def md : Nat → Nat
  | 0 => 0
  | a + 1 => if md a + 1 = m + 1 then 0 else md a + 1

theorem ite_t {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : c) : @ite α c d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_f {α : Type} {c : Prop} [d : Decidable c] (a b : α) (h : ¬ c) : @ite α c d a b = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

theorem md_lt : ∀ a, md m a < m + 1
  | 0 => Nat.zero_lt_succ m
  | a + 1 => by
    show (if md m a + 1 = m + 1 then 0 else md m a + 1) < m + 1
    by_cases h : md m a + 1 = m + 1
    · rw [ite_t _ _ h]; exact Nat.zero_lt_succ m
    · rw [ite_f _ _ h]
      exact Nat.lt_of_le_of_ne (md_lt a) h

/-- Below p, md is the identity. -/
theorem md_small : ∀ a, a < m + 1 → md m a = a
  | 0, _ => rfl
  | a + 1, h => by
    show (if md m a + 1 = m + 1 then 0 else md m a + 1) = a + 1
    have ha : md m a = a := md_small a (Nat.lt_of_succ_lt h)
    rw [ha]
    have hne : ¬ a + 1 = m + 1 := fun e => Nat.lt_irrefl (m + 1) (e ▸ h)
    rw [ite_f _ _ hne]

theorem md_idem (a : Nat) : md m (md m a) = md m a := md_small m _ (md_lt m a)

/-- One step: `md (a + 1)` depends only on `md a`. -/
theorem md_succ_congr (a b : Nat) (h : md m a = md m b) : md m (a + 1) = md m (b + 1) := by
  show (if md m a + 1 = m + 1 then 0 else md m a + 1) = (if md m b + 1 = m + 1 then 0 else md m b + 1)
  rw [h]

theorem md_add_congr (a b : Nat) (h : md m a = md m b) : ∀ c, md m (a + c) = md m (b + c)
  | 0 => h
  | c + 1 => md_succ_congr m (a + c) (b + c) (md_add_congr a b h c)

theorem md_add (a b : Nat) : md m (a + b) = md m (md m a + b) := by
  rw [Nat.add_comm a b, Nat.add_comm (md m a) b]
  have : ∀ c, md m (c + a) = md m (c + md m a) := by
    intro c
    induction c with
    | zero => rw [Nat.zero_add, Nat.zero_add, md_idem]
    | succ c ih =>
      rw [Nat.succ_add, Nat.succ_add]
      exact md_succ_congr m _ _ ih
  exact this b

/-- `md p = 0`. -/
theorem md_self : md m (m + 1) = 0 := by
  show (if md m m + 1 = m + 1 then 0 else md m m + 1) = 0
  rw [md_small m m (Nat.lt_succ_self m), ite_t _ _ rfl]

theorem md_add_p (a : Nat) : md m (a + (m + 1)) = md m a := by
  rw [Nat.add_comm, md_add, md_self, Nat.zero_add]

theorem md_add_mul (a : Nat) : ∀ q, md m (a + q * (m + 1)) = md m a
  | 0 => by rw [nzero_mul]; rfl
  | q + 1 => by
    rw [nsucc_mul, ← nadd_assoc, md_add_p, md_add_mul a q]

/-- `a = md a + q p` for some `q`. -/
theorem md_spec : ∀ a, ∃ q, a = md m a + q * (m + 1)
  | 0 => ⟨0, by show 0 = 0 + 0 * (m + 1); rw [nzero_mul]⟩
  | a + 1 => by
    obtain ⟨q, hq⟩ := md_spec a
    have hq1 : a + 1 = md m a + 1 + q * (m + 1) := by
      rw [Nat.add_right_comm]; exact congrArg (· + 1) hq
    show ∃ q, a + 1 = (if md m a + 1 = m + 1 then 0 else md m a + 1) + q * (m + 1)
    by_cases h : md m a + 1 = m + 1
    · refine ⟨q + 1, ?_⟩
      rw [ite_t _ _ h, Nat.zero_add, nsucc_mul, hq1, h, Nat.add_comm]
    · exact ⟨q, by rw [ite_f _ _ h]; exact hq1⟩

theorem md_mul (a b : Nat) : md m (a * b) = md m (md m a * b) := by
  obtain ⟨q, hq⟩ := md_spec m a
  have e : a * b = md m a * b + (q * b) * (m + 1) := by
    have h1 : a * b = (md m a + q * (m + 1)) * b := congrArg (· * b) hq
    rw [h1, nright_distrib, nmul_assoc, nmul_comm (m + 1) b, ← nmul_assoc]
  rw [e, md_add_mul]

theorem md_add2 (a b : Nat) : md m (a + b) = md m (md m a + md m b) := by
  rw [md_add, Nat.add_comm, md_add, Nat.add_comm]

theorem md_mul2 (a b : Nat) : md m (a * b) = md m (md m a * md m b) := by
  rw [md_mul, Nat.mul_comm, md_mul, Nat.mul_comm]

/-! ## The ring ℤ/p -/

abbrev Zp := {a : Nat // a < m + 1}

def mk (a : Nat) : Zp m := ⟨md m a, md_lt m a⟩

theorem mk_val (x : Zp m) : mk m x.val = x := Subtype.ext (md_small m x.val x.property)

def ring : DetChain.CRing (Zp m) where
  add := fun x y => mk m (x.val + y.val)
  mul := fun x y => mk m (x.val * y.val)
  neg := fun x => mk m (m * x.val)
  zero := mk m 0
  one := mk m 1
  add_assoc := fun x y z => Subtype.ext (by
    show md m (md m (x.val + y.val) + z.val) = md m (x.val + md m (y.val + z.val))
    rw [← md_add m (x.val + y.val) z.val, Nat.add_comm x.val (md m (y.val + z.val)),
      ← md_add m (y.val + z.val) x.val, nadd_assoc, Nat.add_comm (y.val + z.val) x.val])
  add_comm := fun x y => Subtype.ext (by show md m (x.val + y.val) = md m (y.val + x.val); rw [Nat.add_comm])
  zero_add := fun x => Subtype.ext (by
    show md m (md m 0 + x.val) = x.val
    rw [show md m 0 = 0 from rfl, Nat.zero_add]; exact md_small m x.val x.property)
  add_neg := fun x => Subtype.ext (by
    show md m (x.val + md m (m * x.val)) = md m 0
    rw [Nat.add_comm, ← md_add]
    have e : m * x.val + x.val = 0 + x.val * (m + 1) := by
      rw [Nat.zero_add, nmul_comm m x.val]; rfl
    rw [e, md_add_mul])
  mul_assoc := fun x y z => Subtype.ext (by
    show md m (md m (x.val * y.val) * z.val) = md m (x.val * md m (y.val * z.val))
    rw [← md_mul, nmul_comm x.val (md m (y.val * z.val)), ← md_mul, nmul_assoc, nmul_comm (y.val * z.val)])
  mul_comm := fun x y => Subtype.ext (by show md m (x.val * y.val) = md m (y.val * x.val); rw [nmul_comm])
  one_mul := fun x => Subtype.ext (by
    show md m (md m 1 * x.val) = x.val
    rw [← md_mul, nmul_comm, nmul_one]; exact md_small m x.val x.property)
  distrib := fun x y z => Subtype.ext (by
    show md m (x.val * md m (y.val + z.val)) = md m (md m (x.val * y.val) + md m (x.val * z.val))
    rw [nmul_comm, ← md_mul, ← md_add2, nmul_comm, nleft_distrib])

theorem nsm_one_val : ∀ n, (Frobenius.nsm (ring m) n (ring m).one).val = md m n
  | 0 => rfl
  | n + 1 => by
    show md m ((Frobenius.nsm (ring m) n (ring m).one).val + md m 1) = md m (n + 1)
    rw [nsm_one_val n, ← md_add2]

/-- ℤ/p has characteristic p. -/
theorem char_p : Frobenius.nsm (ring m) (m + 1) (ring m).one = (ring m).zero :=
  Subtype.ext ((nsm_one_val m (m + 1)).trans (md_self m))

theorem every_elem (x : Zp m) : Frobenius.nsm (ring m) x.val (ring m).one = x :=
  Subtype.ext ((nsm_one_val m x.val).trans (md_small m x.val x.property))

theorem pw_one_r (k : Nat) : Frobenius.pw (ring m) (ring m).one k = (ring m).one := by
  induction k with
  | zero => rfl
  | succ k ih => show (ring m).mul (Frobenius.pw (ring m) (ring m).one k) (ring m).one = (ring m).one; rw [ih]; exact (ring m).one_mul _

/-- **Fermat's little theorem in ℤ/p** (p = j + 2 prime): `x^p = x` for every `x`. -/
theorem fermat (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (x : Zp (j + 1)) :
    Frobenius.pw (ring (j + 1)) x (j + 1 + 1) = x := by
  rw [← every_elem (j + 1) x]
  generalize x.val = n
  induction n with
  | zero =>
    show Frobenius.pw (ring (j + 1)) (ring (j + 1)).zero (j + 1 + 1) = (ring (j + 1)).zero
    exact DetChain.mul_zero (ring (j + 1)) _
  | succ n ih =>
    show Frobenius.pw (ring (j + 1)) ((ring (j + 1)).add (Frobenius.nsm (ring (j + 1)) n (ring (j + 1)).one) (ring (j + 1)).one) (j + 1 + 1)
      = (ring (j + 1)).add (Frobenius.nsm (ring (j + 1)) n (ring (j + 1)).one) (ring (j + 1)).one
    rw [Frobenius.frob_add (ring (j + 1)) j hpr (char_p (j + 1)), ih, pw_one_r]

/-! ## ℤ/p is a field -/

/-- `md a = 0` iff `p | a`. -/
theorem md_zero_dv (a : Nat) (h : md m a = 0) : Dv (m + 1) a := by
  obtain ⟨q, hq⟩ := md_spec m a
  rw [h, Nat.zero_add] at hq
  exact ⟨q, hq⟩

theorem dv_md_zero (a : Nat) (h : Dv (m + 1) a) : md m a = 0 := by
  obtain ⟨q, hq⟩ := h
  rw [hq]
  have := md_add_mul m 0 q
  rw [Nat.zero_add] at this
  exact this

/-- **No zero divisors in ℤ/p** (p = j + 2 prime), from Euclid's lemma. -/
theorem nozd (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) :
    DetChain.NoZD (ring (j + 1)) := fun x y hxy => by
  have h0 : md (j + 1) (x.val * y.val) = 0 := congrArg Subtype.val hxy
  have hd := md_zero_dv (j + 1) _ h0
  -- x.val = (x.val - 0): write x.val as (a + 1) or 0
  cases hx : x.val with
  | zero => exact Or.inl (Subtype.ext (by show x.val = md (j + 1) 0; rw [hx]; rfl))
  | succ a =>
    rw [hx] at hd
    cases euclid_core j a y.val hpr hd with
    | inl h =>
      have := dv_md_zero (j + 1) _ h
      rw [← hx, md_small (j + 1) x.val x.property] at this
      exact Or.inl (Subtype.ext (by show x.val = md (j + 1) 0; rw [this]; rfl))
    | inr h =>
      have := dv_md_zero (j + 1) _ h
      rw [md_small (j + 1) y.val y.property] at this
      exact Or.inr (Subtype.ext (by show y.val = md (j + 1) 0; rw [this]; rfl))

/-- **Units**: `x ≠ 0 ⇒ x^(p−1) = 1` and `x^(p−2)` is the inverse. -/
theorem unit_pow (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (x : Zp (j + 1))
    (hx : x ≠ (ring (j + 1)).zero) : Frobenius.pw (ring (j + 1)) x (j + 1) = (ring (j + 1)).one := by
  have hf := fermat j hpr x
  -- x · (x^(p−1) − 1) = 0
  have e : (ring (j + 1)).mul x (DetChain.CRing.add (ring (j + 1)) (Frobenius.pw (ring (j + 1)) x (j + 1))
      ((ring (j + 1)).neg (ring (j + 1)).one)) = (ring (j + 1)).zero := by
    rw [(ring (j + 1)).distrib, DetChain.CRing.mul_comm (ring (j + 1)) x (Frobenius.pw (ring (j + 1)) x (j + 1))]
    show (ring (j + 1)).add (Frobenius.pw (ring (j + 1)) x (j + 1 + 1)) _ = _
    rw [hf, mul_neg_z (ring (j + 1)), (ring (j + 1)).mul_comm, (ring (j + 1)).one_mul, (ring (j + 1)).add_neg]
  cases nozd j hpr _ _ e with
  | inl h => exact absurd h hx
  | inr h =>
    have := congrArg (fun t => (ring (j + 1)).add t (ring (j + 1)).one) h
    have h' : (ring (j + 1)).add ((ring (j + 1)).add (Frobenius.pw (ring (j + 1)) x (j + 1))
        ((ring (j + 1)).neg (ring (j + 1)).one)) (ring (j + 1)).one = (ring (j + 1)).add (ring (j + 1)).zero (ring (j + 1)).one := this
    rw [(ring (j + 1)).add_assoc, DetChain.add_neg' (ring (j + 1)), DetChain.add_zero', (ring (j + 1)).zero_add] at h'
    exact h'
where
  mul_neg_z (K : DetChain.CRing (Zp (j + 1))) (a b : Zp (j + 1)) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
    rw [K.mul_comm, DetChain.neg_mul_left, K.mul_comm]

/-- **Inverses**: `x^(p−2) · x = 1` for `x ≠ 0`, so ℤ/p is a field. -/
theorem inv_exists (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (x : Zp (j + 1))
    (hx : x ≠ (ring (j + 1)).zero) : (ring (j + 1)).mul (Frobenius.pw (ring (j + 1)) x j) x = (ring (j + 1)).one :=
  unit_pow j hpr x hx

end ZMod

#print axioms ZMod.ring
#print axioms ZMod.ite_t
#print axioms ZMod.ite_f
#print axioms ZMod.md_lt
#print axioms ZMod.md_small
#print axioms ZMod.md_idem
#print axioms ZMod.md_succ_congr
#print axioms ZMod.md_add_congr
#print axioms ZMod.md_add
#print axioms ZMod.md_self
#print axioms ZMod.md_add_p
#print axioms ZMod.md_add_mul
#print axioms ZMod.md_spec
#print axioms ZMod.md_mul
#print axioms ZMod.md_add2
#print axioms ZMod.md_mul2
#print axioms ZMod.mk_val
#print axioms ZMod.nsm_one_val
#print axioms ZMod.char_p
#print axioms ZMod.every_elem
#print axioms ZMod.pw_one_r
#print axioms ZMod.fermat
#print axioms ZMod.unit_pow
#print axioms ZMod.inv_exists
#print axioms ZMod.nozd
#print axioms ZMod.dv_md_zero
#print axioms ZMod.md_zero_dv
