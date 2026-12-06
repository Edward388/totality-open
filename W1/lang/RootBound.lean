/-
  lang/RootBound — T43, cycle 18: a polynomial of degree n over a ring without zero divisors has at most n roots.

  Polynomials are coefficient lists, leading coefficient first: evH (a :: t) x = a x^|t| + evH t x.
    divQ, divR    synthetic division of acc :: t by x − r (quotient keeps the leading coefficient acc, one shorter)
    div_identity  evH (acc :: t) x = (x − r) · evH (divQ r acc t) x + divR r acc t
    rem_root      divR r acc t = evH (acc :: t) r
    root_bound    leading coefficient ≠ 0, length n + 1, rs distinct roots ⇒ |rs| ≤ n
  Used next for: x^((p−1)/2) = 1 has at most (p−1)/2 solutions (hard half of Euler), and (ℤ/p)^× is cyclic.

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Frobenius
import W1.YMChain

namespace RootBound

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

def evH (x : R) : List R → R
  | [] => K.zero
  | a :: t => K.add (K.mul a (pw K x t.length)) (evH x t)

/-- Synthetic division with accumulator: quotient and remainder of `acc :: t` by `x − r`. -/
def divQ (r : R) : R → List R → List R
  | _, [] => []
  | acc, b :: t => acc :: divQ r (K.add b (K.mul r acc)) t

def divR (r : R) : R → List R → R
  | acc, [] => acc
  | acc, b :: t => divR r (K.add b (K.mul r acc)) t

theorem len_divQ (r : R) : ∀ (acc : R) (t : List R), (divQ K r acc t).length = t.length
  | _, [] => rfl
  | _, _ :: t => congrArg Nat.succ (len_divQ r _ t)

theorem sub_mul' (x r y : R) : K.mul (K.add x (K.neg r)) y = K.add (K.mul x y) (K.neg (K.mul r y)) := by
  rw [DetChain.right_distrib, DetChain.neg_mul_left]

/-- **Synthetic division.** `evH (acc :: t) x = (x − r) · evH (divQ r acc t) x + divR r acc t`. -/
theorem div_identity (x r : R) : ∀ (t : List R) (acc : R),
    evH K x (acc :: t) = K.add (K.mul (K.add x (K.neg r)) (evH K x (divQ K r acc t))) (divR K r acc t)
  | [], acc => by
    show K.add (K.mul acc K.one) K.zero = K.add (K.mul (K.add x (K.neg r)) K.zero) acc
    rw [DetChain.mul_zero, K.zero_add, DetChain.add_zero', K.mul_comm, K.one_mul]
  | b :: t, acc => by
    have ih := div_identity x r t (K.add b (K.mul r acc))
    show K.add (K.mul acc (pw K x (t.length + 1))) (K.add (K.mul b (pw K x t.length)) (evH K x t))
      = K.add (K.mul (K.add x (K.neg r))
          (K.add (K.mul acc (pw K x (divQ K r (K.add b (K.mul r acc)) t).length)) (evH K x (divQ K r (K.add b (K.mul r acc)) t))))
          (divR K r (K.add b (K.mul r acc)) t)
    rw [len_divQ, K.distrib, K.add_assoc, ← ih]
    show K.add (K.mul acc (K.mul (pw K x t.length) x)) (K.add (K.mul b (pw K x t.length)) (evH K x t))
      = K.add (K.mul (K.add x (K.neg r)) (K.mul acc (pw K x t.length)))
          (K.add (K.mul (K.add b (K.mul r acc)) (pw K x t.length)) (evH K x t))
    rw [sub_mul' K, DetChain.right_distrib K b (K.mul r acc), K.mul_assoc r acc,
      K.add_comm (K.mul b (pw K x t.length)) (K.mul r (K.mul acc (pw K x t.length))),
      K.add_assoc (K.mul r (K.mul acc (pw K x t.length))), K.add_assoc (K.mul x (K.mul acc (pw K x t.length))),
      ← K.add_assoc (K.neg (K.mul r (K.mul acc (pw K x t.length)))), DetChain.add_neg' K, K.zero_add,
      K.mul_comm (pw K x t.length) x, ← K.mul_assoc acc x, K.mul_comm acc x, K.mul_assoc]

theorem rem_root (r acc : R) (t : List R) : divR K r acc t = evH K r (acc :: t) := by
  rw [div_identity K r r t acc, K.add_neg, DetChain.zero_mul', K.zero_add]

/-- Pairwise distinct. -/
def Dist : List R → Prop
  | [] => True
  | r :: rs => (∀ s, YMChain.memL s rs → s ≠ r) ∧ Dist rs

/-- **At most n roots.** A polynomial with leading coefficient `acc ≠ 0` and `n` further coefficients
    has at most `n` distinct roots in a ring without zero divisors. -/
theorem root_bound (hK : DetChain.NoZD K) : ∀ (n : Nat) (acc : R) (t : List R), acc ≠ K.zero → t.length = n →
    ∀ rs : List R, Dist rs → (∀ r, YMChain.memL r rs → evH K r (acc :: t) = K.zero) → rs.length ≤ n
  | 0, acc, t, hacc, ht, rs, _, hr => by
    cases t with
    | cons _ _ => exact absurd ht Nat.noConfusion
    | nil =>
      cases rs with
      | nil => exact Nat.le_refl 0
      | cons r _ =>
        exfalso
        have := hr r (Or.inl rfl)
        have e : evH K r [acc] = acc := by
          show K.add (K.mul acc K.one) K.zero = acc
          rw [DetChain.add_zero', K.mul_comm, K.one_mul]
        rw [e] at this
        exact hacc this
  | n + 1, acc, t, hacc, ht, rs, hd, hr => by
    cases rs with
    | nil => exact Nat.zero_le _
    | cons r rs' =>
      cases t with
      | nil => exact absurd ht Nat.noConfusion
      | cons b t' =>
        have ht' : t'.length = n := Nat.succ.inj ht
        -- p(x) = (x − r) q(x), q = acc :: divQ r (b + r acc) t'
        have hrem : divR K r acc (b :: t') = K.zero := by rw [rem_root]; exact hr r (Or.inl rfl)
        have hq : ∀ s, YMChain.memL s rs' → evH K s (acc :: divQ K r (K.add b (K.mul r acc)) t') = K.zero := by
          intro s hs
          have hps := hr s (Or.inr hs)
          rw [div_identity K s r (b :: t') acc, hrem, DetChain.add_zero'] at hps
          cases hK _ _ hps with
          | inl h0 =>
            exfalso
            apply hd.1 s hs
            have := congrArg (fun z => K.add z r) h0
            have h' : K.add (K.add s (K.neg r)) r = K.add K.zero r := this
            rw [K.add_assoc, DetChain.add_neg' K r, DetChain.add_zero', K.zero_add] at h'
            exact h'
          | inr h1 => exact h1
        have := root_bound hK n acc (divQ K r (K.add b (K.mul r acc)) t') hacc
          ((len_divQ K r _ t').trans ht') rs' hd.2 hq
        exact Nat.succ_le_succ this

end RootBound

#print axioms RootBound.len_divQ
#print axioms RootBound.sub_mul'
#print axioms RootBound.div_identity
#print axioms RootBound.rem_root
#print axioms RootBound.root_bound
