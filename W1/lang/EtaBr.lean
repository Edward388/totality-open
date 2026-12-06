/-
  lang/EtaBr — T51 / G4 (b2), step (E1a-0d): **the list η-product of ESChain is the truncated power series
  (q; q)²_N (q¹¹; q¹¹)²_N** in Trunc (R = ℤ, M = N):
    len_zsub, nth_zsub        zsub keeps the length and subtracts coefficientwise
    nth_zeros_app             zeros k ++ l is q^k · l  (Trunc.shn)
    nth_qpow                  in Trunc, [q^i] (q^k · t) = shn k t i
    Cor N l t                 the list l (length N) has the coefficients of t
    cor_mul1m                 mul1m k ↔ multiplication by 1 − q^k
    pw_add, pw_pw             Q^(m+n) = Q^m Q^n, (Q^a)^b = Q^(ab)
    cor_prodA, cor_prodB      prodA n ↔ · (q; q)²_n, prodB n ↔ · (q¹¹; q¹¹)²_n
    cor_one, cor_eta          etaProd N ↔ (q; q)²_N (q¹¹; q¹¹)²_N
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.ESChain
import W1.lang.TruncC
import W1.lang.QBinom3
import W1.lib.RingTac
import W1.lib.IntRing

namespace EtaBr

open GLnLocal Trunc

abbrev Z := LibInt.intR

theorem len_zsub : ∀ a b : List Int, (ESChain.zsub a b).length = a.length
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: bs => congrArg (· + 1) (len_zsub as bs)

theorem nth_zsub : ∀ (a b : List Int) (i : Nat), i < a.length → ESChain.nth (ESChain.zsub a b) i = ESChain.nth a i - ESChain.nth b i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | x :: as, [], i, _ => by
    show ESChain.nth (x :: as) i = ESChain.nth (x :: as) i - 0
    lib_int
  | x :: as, y :: bs, 0, _ => rfl
  | x :: as, y :: bs, i + 1, h => nth_zsub as bs i (Nat.lt_of_succ_lt_succ h)

theorem nth_zeros_app : ∀ (k : Nat) (l : List Int) (i : Nat), ESChain.nth (ESChain.zeros k ++ l) i = shn Z k (ESChain.nth l) i
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | k + 1, l, i + 1 => nth_zeros_app k l i

theorem len_mul1m (k : Nat) (l : List Int) : (ESChain.mul1m k l).length = l.length := len_zsub _ _

theorem nth_mul1m (k : Nat) (l : List Int) (i : Nat) (h : i < l.length) :
    ESChain.nth (ESChain.mul1m k l) i = ESChain.nth l i - shn Z k (ESChain.nth l) i := by
  show ESChain.nth (ESChain.zsub l (ESChain.zeros k ++ l)) i = _
  rw [nth_zsub l _ i h, nth_zeros_app]

variable (N : Nat)

/-- [q^i] (q^k · t) = shn k t i. -/
theorem nth_qpow (k : Nat) (t : Tup Int N) (i : Nat) (hi : i < N) :
    nth Z N ((TR Z N).mul (Frobenius.pw (TR Z N) (qe Z N) k) t) i = shn Z k (nth Z N t) i := by
  rw [nth_mul Z N _ _ i hi, Trunc.conv_dep_left Z _ (shn Z k (delta Z)) _ i
    (fun j hj => nth_pw Z N k j (Nat.lt_of_le_of_lt hj hi))]
  exact conv_shn Z k _ i

/-- the list l carries the first N coefficients of t. -/
def Cor (l : List Int) (t : Tup Int N) : Prop := l.length = N ∧ ∀ i, i < N → ESChain.nth l i = nth Z N t i

theorem shn_ext : ∀ (k : Nat) (f g : Nat → Int) (i : Nat), (∀ j, j < N → f j = g j) → i < N → shn Z k f i = shn Z k g i
  | 0, _, _, i, h, hi => h i hi
  | _ + 1, _, _, 0, _, _ => rfl
  | k + 1, f, g, i + 1, h, hi => shn_ext k f g i h (Nat.lt_of_succ_lt hi)

theorem one_sub_mul (Q t : Tup Int N) :
    (TR Z N).mul ((TR Z N).add (TR Z N).one ((TR Z N).neg Q)) t = (TR Z N).add t ((TR Z N).neg ((TR Z N).mul Q t)) := by
  lib_ring

/-- **mul1m k ↔ multiplication by 1 − q^k.** -/
theorem cor_mul1m (k : Nat) (l : List Int) (t : Tup Int N) (h : Cor N l t) :
    Cor N (ESChain.mul1m k l) ((TR Z N).mul ((TR Z N).add (TR Z N).one ((TR Z N).neg (Frobenius.pw (TR Z N) (qe Z N) k))) t) := by
  refine ⟨(len_mul1m k l).trans h.1, fun i hi => ?_⟩
  rw [one_sub_mul N, nth_add Z N _ _ i hi]
  show ESChain.nth (ESChain.mul1m k l) i = Z.add (nth Z N t i) (nth Z N (tab N (fun j => Z.neg (nth Z N ((TR Z N).mul (Frobenius.pw (TR Z N) (qe Z N) k) t) j))) i)
  rw [nth_tab Z N _ i hi, nth_qpow N k t i hi, nth_mul1m k l i (h.1.symm ▸ hi), h.2 i hi,
    shn_ext N k (ESChain.nth l) (nth Z N t) i h.2 hi]
  show _ = nth Z N t i + -shn Z k (nth Z N t) i
  lib_int

variable {R : Type} (K : DetChain.CRing R)

theorem pw_add (x : R) (m : Nat) : ∀ n, Frobenius.pw K x (m + n) = K.mul (Frobenius.pw K x m) (Frobenius.pw K x n)
  | 0 => by
    show Frobenius.pw K x m = K.mul (Frobenius.pw K x m) K.one
    rw [K.mul_comm, K.one_mul]
  | n + 1 => by
    show K.mul (Frobenius.pw K x (m + n)) x = K.mul (Frobenius.pw K x m) (K.mul (Frobenius.pw K x n) x)
    rw [pw_add x m n, K.mul_assoc]

theorem pw_pw (x : R) (a : Nat) : ∀ b, Frobenius.pw K (Frobenius.pw K x a) b = Frobenius.pw K x (a * b)
  | 0 => rfl
  | b + 1 => by
    show K.mul (Frobenius.pw K (Frobenius.pw K x a) b) (Frobenius.pw K x a) = Frobenius.pw K x (a * b + a)
    rw [pw_pw x a b, pw_add K x (a * b) a]

theorem sq_step (t F P : Tup Int N) :
    (TR Z N).mul ((TR Z N).mul F ((TR Z N).mul F t)) ((TR Z N).mul P P) =
      (TR Z N).mul t ((TR Z N).mul ((TR Z N).mul P F) ((TR Z N).mul P F)) := by
  lib_ring

/-- **prodA n ↔ · (q; q)²_n.** -/
theorem cor_prodA : ∀ (n : Nat) (l : List Int) (t : Tup Int N), Cor N l t →
    Cor N (ESChain.prodA n l) ((TR Z N).mul t ((TR Z N).mul (QBinom.pp (TR Z N) (qe Z N) n) (QBinom.pp (TR Z N) (qe Z N) n)))
  | 0, l, t, h => by
    show Cor N l ((TR Z N).mul t ((TR Z N).mul (TR Z N).one (TR Z N).one))
    rw [show (TR Z N).mul t ((TR Z N).mul (TR Z N).one (TR Z N).one) = t by lib_ring]
    exact h
  | n + 1, l, t, h => by
    have h2 := cor_prodA n _ _ (cor_mul1m N (n + 1) _ _ (cor_mul1m N (n + 1) l t h))
    show Cor N (ESChain.prodA n (ESChain.mul1m (n + 1) (ESChain.mul1m (n + 1) l))) ((TR Z N).mul t ((TR Z N).mul
      ((TR Z N).mul (QBinom.pp (TR Z N) (qe Z N) n) ((TR Z N).add (TR Z N).one ((TR Z N).neg (Frobenius.pw (TR Z N) (qe Z N) (n + 1)))))
      ((TR Z N).mul (QBinom.pp (TR Z N) (qe Z N) n) ((TR Z N).add (TR Z N).one ((TR Z N).neg (Frobenius.pw (TR Z N) (qe Z N) (n + 1)))))))
    rw [← sq_step N t _ (QBinom.pp (TR Z N) (qe Z N) n)]
    exact h2

/-- **prodB n ↔ · (q¹¹; q¹¹)²_n.** -/
theorem cor_prodB : ∀ (n : Nat) (l : List Int) (t : Tup Int N), Cor N l t →
    Cor N (ESChain.prodB n l) ((TR Z N).mul t ((TR Z N).mul (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) n)
      (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) n)))
  | 0, l, t, h => by
    show Cor N l ((TR Z N).mul t ((TR Z N).mul (TR Z N).one (TR Z N).one))
    rw [show (TR Z N).mul t ((TR Z N).mul (TR Z N).one (TR Z N).one) = t by lib_ring]
    exact h
  | n + 1, l, t, h => by
    have h2 := cor_prodB n _ _ (cor_mul1m N (11 * (n + 1)) _ _ (cor_mul1m N (11 * (n + 1)) l t h))
    show Cor N (ESChain.prodB n (ESChain.mul1m (11 * (n + 1)) (ESChain.mul1m (11 * (n + 1)) l))) _
    show Cor N _ ((TR Z N).mul t ((TR Z N).mul
      ((TR Z N).mul (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) n)
        ((TR Z N).add (TR Z N).one ((TR Z N).neg (Frobenius.pw (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) (n + 1)))))
      ((TR Z N).mul (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) n)
        ((TR Z N).add (TR Z N).one ((TR Z N).neg (Frobenius.pw (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) (n + 1)))))))
    rw [pw_pw (TR Z N) (qe Z N) 11 (n + 1), ← sq_step N t _ (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) n)]
    exact h2

theorem len_zeros : ∀ k, (ESChain.zeros k).length = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (len_zeros k)

theorem nth_zeros : ∀ k i, ESChain.nth (ESChain.zeros k) i = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, i + 1 => nth_zeros k i

theorem cor_one : Cor N (ESChain.oneS N) (TR Z N).one := by
  refine ⟨?_, fun i hi => ?_⟩
  · cases N with
    | zero => rfl
    | succ N => exact congrArg (· + 1) (len_zeros N)
  · show _ = nth Z N (tab N (delta Z)) i
    rw [nth_tab Z N _ i hi]
    cases N with
    | zero => exact absurd hi (Nat.not_lt_zero i)
    | succ N =>
      cases i with
      | zero => rfl
      | succ i => exact nth_zeros N i

/-- **etaProd N carries the first N coefficients of (q; q)²_N (q¹¹; q¹¹)²_N.** -/
theorem cor_eta : Cor N (ESChain.etaProd N)
    ((TR Z N).mul ((TR Z N).mul (TR Z N).one ((TR Z N).mul (QBinom.pp (TR Z N) (qe Z N) N) (QBinom.pp (TR Z N) (qe Z N) N)))
      ((TR Z N).mul (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) N) (QBinom.pp (TR Z N) (Frobenius.pw (TR Z N) (qe Z N) 11) N))) :=
  cor_prodB N N _ _ (cor_prodA N N _ _ (cor_one N))

end EtaBr

#print axioms EtaBr.len_zsub
#print axioms EtaBr.nth_zsub
#print axioms EtaBr.nth_zeros_app
#print axioms EtaBr.len_mul1m
#print axioms EtaBr.nth_mul1m
#print axioms EtaBr.nth_qpow
#print axioms EtaBr.Cor
#print axioms EtaBr.shn_ext
#print axioms EtaBr.one_sub_mul
#print axioms EtaBr.cor_mul1m
#print axioms EtaBr.pw_add
#print axioms EtaBr.pw_pw
#print axioms EtaBr.sq_step
#print axioms EtaBr.cor_prodA
#print axioms EtaBr.cor_prodB
#print axioms EtaBr.len_zeros
#print axioms EtaBr.nth_zeros
#print axioms EtaBr.cor_one
#print axioms EtaBr.cor_eta
