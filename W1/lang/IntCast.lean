/-
  lang/IntCast — T43, cycle 47: the cast ℤ → R into any commutative ring is additive (to compare integer character
  sums with 𝔽_p-valued ones).

  castN, castZ from lib/Ring (castN (n + 1) = 1 + castN n; castZ on ofNat / negSucc).
    castN_add        castN (a + b) = castN a + castN b
    castZ_sNN        castZ (a ⊖ b) = castN a − castN b
    castZ_add        castZ (x + y) = castZ x + castZ y
    castZ_neg_nat    castZ (−n) = −castN n
    castZ_sum        castZ (Σ f) = Σ castZ ∘ f
    castN_mk         in ℤ/p: castN n = mk n
  Next: reduce Σ_x χ(x³ − x) = ±2u (CMModular) mod p and compare with the Hasse invariant (HasseCM): Gauss's congruence
  C((p−1)/2, (p−1)/4) ≡ ±2u (mod p).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lib.IntRing
import W1.lang.TwoPower

namespace IntCast

open LibRing LibInt YMChain

variable {R : Type} (K : DetChain.CRing R)

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by
    show castN K a = K.add (castN K a) K.zero
    rw [DetChain.add_zero']
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]
    lib_ring

theorem castZ_sNN (a b : Nat) : castZ K (Int.subNatNat a b) = K.add (castN K a) (K.neg (castN K b)) := by
  cases Nat.lt_or_ge a b with
  | inr hge =>
    match Nat.le.dest hge with
    | ⟨d, hd⟩ =>
      have e : Int.subNatNat a b = Int.ofNat d := by
        have h1 := sNN_add_k d 0 b
        rw [Nat.zero_add] at h1
        rw [← hd, show b + d = d + b by lib_nat, h1, sNN_zero]
      rw [e, ← hd, castN_add]
      show castN K d = _
      lib_ring
  | inl hlt =>
    match Nat.le.dest hlt with
    | ⟨d, hd⟩ =>
      have e : Int.subNatNat a b = Int.negSucc d := by
        have h2 := sNN_add_k 0 (d + 1) a
        rw [Nat.zero_add] at h2
        rw [← hd, show a + 1 + d = (d + 1) + a by lib_nat, h2]
        rfl
      rw [e, ← hd, show a + 1 + d = a + (d + 1) by lib_nat, castN_add]
      show K.neg (castN K (d + 1)) = _
      lib_ring

theorem castZ_repr (x : Int) : castZ K x = K.add (castN K (pos x)) (K.neg (castN K (ng x))) := by
  conv => lhs; rw [LibInt.repr x]
  exact castZ_sNN K _ _

theorem castZ_add (x y : Int) : castZ K (x + y) = K.add (castZ K x) (castZ K y) := by
  rw [add_pn, castZ_sNN, castZ_repr K x, castZ_repr K y, castN_add, castN_add]
  lib_ring

theorem castZ_neg_nat : ∀ n : Nat, castZ K (-Int.ofNat n) = K.neg (castN K n)
  | 0 => by
    show castZ K 0 = K.neg K.zero
    exact (DetChain.neg_unique K _ _ (K.zero_add K.zero))
  | n + 1 => rfl

theorem castZ_sum {A : Type} (f : A → Int) : ∀ l : List A,
    castZ K (sumK intR f l) = sumK K (fun a => castZ K (f a)) l
  | [] => rfl
  | a :: l => by
    show castZ K (f a + sumK intR f l) = K.add (castZ K (f a)) (sumK K (fun a => castZ K (f a)) l)
    rw [castZ_add, castZ_sum f l]

theorem castN_mk (m : Nat) : ∀ n, castN (ZMod.ring m) n = ZMod.mk m n
  | 0 => rfl
  | n + 1 => by
    show (ZMod.ring m).add (ZMod.ring m).one (castN (ZMod.ring m) n) = ZMod.mk m (n + 1)
    rw [castN_mk m n, (ZMod.ring m).add_comm, TwoPower.mk_add_one]

end IntCast

#print axioms IntCast.castN_add
#print axioms IntCast.castZ_sNN
#print axioms IntCast.castZ_repr
#print axioms IntCast.castZ_add
#print axioms IntCast.castZ_neg_nat
#print axioms IntCast.castZ_sum
#print axioms IntCast.castN_mk
