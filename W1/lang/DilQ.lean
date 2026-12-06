/-
  lang/DilQ — T51 / G4 (b2), step (E1a-0a): **the substitution q ↦ q² on coefficient sequences is multiplicative**.
  For f : ℕ → R put dil f = (f 0, 0, f 1, 0, f 2, 0, …) (the series f(q²)). Then for the Cauchy product
  (GLnLocal.conv):
    dil_even   dil f (2k) = f k
    dil_odd    dil f (2k + 1) = 0
    conv_dil   conv (dil c) (dil h) (2k) = conv c h k
    conv_dil1  conv (dil c) (dil h) (2k + 1) = 0
  i.e. dil (c·h) = dil c · dil h — the step f(q²) = g(q)² for f = η(z)²η(11z)², g = η(2z)η(22z) needs exactly this.
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.GLnLocal

namespace DilQ

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

/-- f(q²). -/
def dil : (Nat → R) → Nat → R
  | f, 0 => f 0
  | _, 1 => K.zero
  | f, n + 2 => dil (fun i => f (i + 1)) n

theorem dil_even : ∀ (k : Nat) (f : Nat → R), dil K f (2 * k) = f k
  | 0, _ => rfl
  | k + 1, f => by
    show dil K (fun i => f (i + 1)) (2 * k) = f (k + 1)
    exact dil_even k (fun i => f (i + 1))

theorem dil_odd : ∀ (k : Nat) (f : Nat → R), dil K f (2 * k + 1) = K.zero
  | 0, _ => rfl
  | k + 1, f => by
    show dil K (fun i => f (i + 1)) (2 * k + 1) = K.zero
    exact dil_odd k (fun i => f (i + 1))

/-- the shifted dilation is the right shift of the dilation of the shift. -/
theorem shift_dil (c : Nat → R) : ∀ i, dil K c (i + 1) = sR K (dil K (fun j => c (j + 1))) i
  | 0 => rfl
  | _ + 1 => rfl

theorem conv_sR (g H : Nat → R) (m : Nat) : conv K (sR K g) H (m + 1) = conv K g H m := by
  show K.add (K.mul K.zero (H (m + 1))) (conv K (fun i => sR K g (i + 1)) H m) = conv K g H m
  rw [DetChain.zero_mul' K, K.zero_add]
  exact conv_ext_left K _ _ H (fun _ => rfl) m

theorem conv_succ (c H : Nat → R) (m : Nat) :
    conv K c H (m + 1) = K.add (K.mul (c 0) (H (m + 1))) (conv K (fun i => c (i + 1)) H m) := rfl

theorem conv_dil_all : ∀ (k : Nat) (c h : Nat → R),
    conv K (dil K c) (dil K h) (2 * k) = conv K c h k ∧ conv K (dil K c) (dil K h) (2 * k + 1) = K.zero
  | 0, c, h => by
    refine ⟨rfl, ?_⟩
    show K.add (K.mul (c 0) K.zero) (conv K (fun i => dil K c (i + 1)) (dil K h) 0) = K.zero
    show K.add (K.mul (c 0) K.zero) (K.mul K.zero (h 0)) = K.zero
    rw [DetChain.mul_zero K, DetChain.zero_mul' K, K.zero_add]
  | k + 1, c, h => by
    have ih := conv_dil_all k (fun i => c (i + 1)) h
    have e1 : ∀ m, conv K (fun i => dil K c (i + 1)) (dil K h) (m + 1) = conv K (dil K (fun j => c (j + 1))) (dil K h) m :=
      fun m => (conv_ext_left K _ _ _ (shift_dil K c) (m + 1)).trans (conv_sR K _ _ m)
    refine ⟨?_, ?_⟩
    · show conv K (dil K c) (dil K h) (2 * k + 1 + 1) = conv K c h (k + 1)
      rw [conv_succ K _ _ (2 * k + 1), e1 (2 * k), ih.1]
      show K.add (K.mul (c 0) (dil K h (2 * (k + 1)))) (conv K (fun i => c (i + 1)) h k) = _
      rw [dil_even K (k + 1) h]
      rfl
    · show conv K (dil K c) (dil K h) (2 * k + 2 + 1) = K.zero
      rw [conv_succ K _ _ (2 * k + 2), show 2 * k + 2 = 2 * k + 1 + 1 from rfl, e1 (2 * k + 1), ih.2]
      show K.add (K.mul (c 0) (dil K h (2 * (k + 1) + 1))) K.zero = K.zero
      rw [dil_odd K (k + 1) h, DetChain.mul_zero K, K.zero_add]

theorem conv_dil (k : Nat) (c h : Nat → R) : conv K (dil K c) (dil K h) (2 * k) = conv K c h k :=
  (conv_dil_all K k c h).1

theorem conv_dil1 (k : Nat) (c h : Nat → R) : conv K (dil K c) (dil K h) (2 * k + 1) = K.zero :=
  (conv_dil_all K k c h).2

end DilQ

#print axioms DilQ.dil
#print axioms DilQ.dil_even
#print axioms DilQ.dil_odd
#print axioms DilQ.shift_dil
#print axioms DilQ.conv_sR
#print axioms DilQ.conv_succ
#print axioms DilQ.conv_dil_all
#print axioms DilQ.conv_dil
#print axioms DilQ.conv_dil1
