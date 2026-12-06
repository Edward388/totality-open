/-
  lang/TruncRes — T51 / G4 (b2), step (E1a-0e): **restriction R[q]/(q^M) → R[q]/(q^m), m ≤ M, is a ring map**,
  so identities proved at one truncation length pass to every shorter one.
    res           res a = tab m (nth a)
    nth_res       nth (res a) k = nth a k for k < m
    res_add, res_mul, res_neg, res_one, res_pw, res_pp, res_qe
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.TruncC
import W1.lang.QBinom3

namespace TruncRes

open GLnLocal Trunc

variable {R : Type} (K : DetChain.CRing R) (M m : Nat)

def res (a : Tup R M) : Tup R m := tab m (nth K M a)

theorem nth_res (a : Tup R M) (k : Nat) (hk : k < m) : nth K m (res K M m a) k = nth K M a k := nth_tab K m _ k hk

theorem res_add (hm : m ≤ M) (a b : Tup R M) : res K M m ((TR K M).add a b) = (TR K m).add (res K M m a) (res K M m b) := by
  apply tup_ext K m
  intro k hk
  rw [nth_res K M m _ k hk, nth_add K M _ _ k (Nat.lt_of_lt_of_le hk hm), nth_add K m _ _ k hk, nth_res K M m a k hk,
    nth_res K M m b k hk]

theorem res_mul (hm : m ≤ M) (a b : Tup R M) : res K M m ((TR K M).mul a b) = (TR K m).mul (res K M m a) (res K M m b) := by
  apply tup_ext K m
  intro k hk
  rw [nth_res K M m _ k hk, nth_mul K M _ _ k (Nat.lt_of_lt_of_le hk hm), nth_mul K m _ _ k hk,
    conv_dep_left K (nth K m (res K M m a)) (nth K M a) _ k (fun j hj => nth_res K M m a j (Nat.lt_of_le_of_lt hj hk))]
  exact (conv_dep K _ _ _ k (fun j hj => nth_res K M m b j (Nat.lt_of_le_of_lt hj hk))).symm

theorem res_neg (hm : m ≤ M) (a : Tup R M) : res K M m ((TR K M).neg a) = (TR K m).neg (res K M m a) := by
  apply tup_ext K m
  intro k hk
  rw [nth_res K M m _ k hk]
  show nth K M (tab M (fun i => K.neg (nth K M a i))) k = nth K m (tab m (fun i => K.neg (nth K m (res K M m a) i))) k
  rw [nth_tab K M _ k (Nat.lt_of_lt_of_le hk hm), nth_tab K m _ k hk, nth_res K M m a k hk]

theorem res_one (hm : m ≤ M) : res K M m (TR K M).one = (TR K m).one := by
  apply tup_ext K m
  intro k hk
  rw [nth_res K M m _ k hk]
  show nth K M (tab M (delta K)) k = nth K m (tab m (delta K)) k
  rw [nth_tab K M _ k (Nat.lt_of_lt_of_le hk hm), nth_tab K m _ k hk]

theorem res_pw (hm : m ≤ M) (a : Tup R M) : ∀ n, res K M m (Frobenius.pw (TR K M) a n) = Frobenius.pw (TR K m) (res K M m a) n
  | 0 => res_one K M m hm
  | n + 1 => by
    show res K M m ((TR K M).mul (Frobenius.pw (TR K M) a n) a) = (TR K m).mul (Frobenius.pw (TR K m) (res K M m a) n) (res K M m a)
    rw [res_mul K M m hm, res_pw hm a n]

theorem res_pp (hm : m ≤ M) (Q : Tup R M) : ∀ n, res K M m (QBinom.pp (TR K M) Q n) = QBinom.pp (TR K m) (res K M m Q) n
  | 0 => res_one K M m hm
  | n + 1 => by
    show res K M m ((TR K M).mul (QBinom.pp (TR K M) Q n) ((TR K M).add (TR K M).one ((TR K M).neg (Frobenius.pw (TR K M) Q (n + 1))))) =
      (TR K m).mul (QBinom.pp (TR K m) (res K M m Q) n)
        ((TR K m).add (TR K m).one ((TR K m).neg (Frobenius.pw (TR K m) (res K M m Q) (n + 1))))
    rw [res_mul K M m hm, res_add K M m hm, res_one K M m hm, res_neg K M m hm, res_pw K M m hm, res_pp hm Q n]

theorem res_qe (hm : m ≤ M) : res K M m (qe K M) = qe K m := by
  apply tup_ext K m
  intro k hk
  rw [nth_res K M m _ k hk]
  show nth K M (tab M (qs K)) k = nth K m (tab m (qs K)) k
  rw [nth_tab K M _ k (Nat.lt_of_lt_of_le hk hm), nth_tab K m _ k hk]

end TruncRes

#print axioms TruncRes.res
#print axioms TruncRes.nth_res
#print axioms TruncRes.res_add
#print axioms TruncRes.res_mul
#print axioms TruncRes.res_neg
#print axioms TruncRes.res_one
#print axioms TruncRes.res_pw
#print axioms TruncRes.res_pp
#print axioms TruncRes.res_qe
