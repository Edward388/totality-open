/-
  lang/TruncC — T47, cycle 561: reading coefficients in R[q]/(q^M) (lang/Trunc, TruncQ).

    nth_add, nth_mul, nth_zero, nth_sumK     coefficients of sums and products
    conv_shn, nth_pwmul                       coefficient k of q^E·a is coefficient k − E of a (shn E)
    Sc c s                                    c is the scalar s (coefficients s·δ)
    sc_mul, sc_one, sc_negone, sc_mulsc, sc_pw, sc_emb    scalars multiply coefficientwise; ±1, integers, powers are scalars
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.TruncQ
import W1.lang.Gz

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

theorem nth_add (a b : Tup R M) (k : Nat) (hk : k < M) : nth K M ((TR K M).add a b) k = K.add (nth K M a k) (nth K M b k) :=
  nth_tab K M _ k hk

theorem nth_mul (a b : Tup R M) (k : Nat) (hk : k < M) : nth K M ((TR K M).mul a b) k = conv K (nth K M a) (nth K M b) k :=
  nth_tab K M _ k hk

theorem nth_zero (k : Nat) (hk : k < M) : nth K M (TR K M).zero k = K.zero := nth_tab K M (fun _ => K.zero) k hk

theorem nth_sumK {A : Type} (f : A → Tup R M) (k : Nat) (hk : k < M) : ∀ l : List A,
    nth K M (YMChain.sumK (TR K M) f l) k = YMChain.sumK K (fun a => nth K M (f a) k) l
  | [] => nth_zero K M k hk
  | a :: l => by
    show nth K M ((TR K M).add (f a) (YMChain.sumK (TR K M) f l)) k = K.add (nth K M (f a) k) (YMChain.sumK K (fun a => nth K M (f a) k) l)
    rw [nth_add K M _ _ k hk, nth_sumK f k hk l]

theorem conv_shn : ∀ E (h : Nat → R) k, conv K (shn K E (delta K)) h k = shn K E h k
  | 0, h, k => conv_delta K h k
  | E + 1, h, k => by
    show conv K (sR K (shn K E (delta K))) h k = sR K (shn K E h) k
    rw [PSer.conv_sR_left]
    cases k with
    | zero => rfl
    | succ k => exact conv_shn E h k

theorem nth_pwmul (E : Nat) (a : Tup R M) (k : Nat) (hk : k < M) :
    nth K M ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) E) a) k = shn K E (nth K M a) k := by
  rw [nth_mul K M _ _ k hk, conv_dep_left K _ (shn K E (delta K)) _ k (fun j hj => nth_pw K M E j (lt_of_le_lt M hj hk)), conv_shn]

def Sc (c : Tup R M) (s : R) : Prop := ∀ j, j < M → nth K M c j = K.mul s (delta K j)

theorem sc_mul (c : Tup R M) (s : R) (h : Sc K M c s) (a : Tup R M) (k : Nat) (hk : k < M) :
    nth K M ((TR K M).mul c a) k = K.mul s (nth K M a k) := by
  rw [nth_mul K M _ _ k hk, conv_dep_left K _ (fun j => K.mul s (delta K j)) _ k (fun j hj => h j (lt_of_le_lt M hj hk)),
    conv_smul_left, conv_delta]

theorem sc_one : Sc K M (TR K M).one K.one := fun j hj => by
  show nth K M (tab M (delta K)) j = _
  rw [nth_tab K M _ j hj]; exact (K.one_mul _).symm

theorem sc_negone : Sc K M ((TR K M).neg (TR K M).one) (K.neg K.one) := fun j hj => by
  show nth K M (tab M (fun k => K.neg (nth K M (tab M (delta K)) k))) j = _
  rw [nth_tab K M _ j hj, nth_tab K M _ j hj]; lib_ring

theorem sc_mulsc (c d : Tup R M) (s t : R) (hc : Sc K M c s) (hd : Sc K M d t) : Sc K M ((TR K M).mul c d) (K.mul s t) :=
  fun j hj => by rw [sc_mul K M c s hc d j hj, hd j hj]; lib_ring

theorem sc_pw (c : Tup R M) (s : R) (hc : Sc K M c s) : ∀ n, Sc K M (Frobenius.pw (TR K M) c n) (Frobenius.pw K s n)
  | 0 => sc_one K M
  | n + 1 => sc_mulsc K M _ c _ s (sc_pw c s hc n) hc

theorem sc_emb : ∀ n, Sc K M (Cheb.emb (TR K M) n) (Cheb.emb K n)
  | 0 => fun j hj => by
    show nth K M (TR K M).zero j = K.mul K.zero (delta K j)
    rw [nth_zero K M j hj]; lib_ring
  | n + 1 => fun j hj => by
    show nth K M ((TR K M).add (Cheb.emb (TR K M) n) (TR K M).one) j = K.mul (K.add (Cheb.emb K n) K.one) (delta K j)
    rw [nth_add K M _ _ j hj, sc_emb n j hj, sc_one K M j hj]; lib_ring

end Trunc

#print axioms Trunc.nth_add
#print axioms Trunc.nth_mul
#print axioms Trunc.nth_zero
#print axioms Trunc.nth_sumK
#print axioms Trunc.conv_shn
#print axioms Trunc.nth_pwmul
#print axioms Trunc.sc_mul
#print axioms Trunc.sc_one
#print axioms Trunc.sc_negone
#print axioms Trunc.sc_mulsc
#print axioms Trunc.sc_pw
#print axioms Trunc.sc_emb
