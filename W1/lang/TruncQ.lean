/-
  lang/TruncQ — T47, cycle 559: the variable q in R[q]/(q^M) (lang/Trunc).

    qe M            q = (0, 1, 0, …)
    shn n f         f shifted right n places
    nth_qmul        coefficient k of q·a is coefficient k − 1 of a (0 at k = 0)
    nth_pw          coefficients of q^n: shn n δ, i.e. 1 at n and 0 elsewhere (below M)
    qe_nil          q^M = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Trunc

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

def qs : Nat → R := sR K (delta K)

def shn : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | n + 1, f => sR K (shn n f)

theorem shn_lt : ∀ n (f : Nat → R) k, k < n → shn K n f k = K.zero
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, k + 1, h => shn_lt n f k (Nat.lt_of_succ_lt_succ h)

theorem shn_ge : ∀ n (f : Nat → R) k, shn K n f (n + k) = f k
  | 0, f, k => by rw [Nat.zero_add]; rfl
  | n + 1, f, k => by
    rw [show n + 1 + k = (n + k) + 1 by lib_nat]
    exact shn_ge n f k

variable (M : Nat)

def qe : Tup R M := tab M (qs K)

theorem nth_qmul (a : Tup R M) (k : Nat) (hk : k < M) : nth K M ((TR K M).mul (qe K M) a) k = sR K (nth K M a) k := by
  show nth K M (tab M (fun k => conv K (nth K M (qe K M)) (nth K M a) k)) k = _
  rw [nth_tab K M _ k hk, conv_dep_left K (nth K M (qe K M)) (qs K) _ k (fun j hj => nth_tab K M (qs K) j (lt_of_le_lt M hj hk))]
  show conv K (sR K (delta K)) (nth K M a) k = _
  rw [PSer.conv_sR_left]
  cases k with
  | zero => rfl
  | succ k => exact conv_delta K _ k

theorem nth_pw : ∀ n k, k < M → nth K M (Frobenius.pw (TR K M) (qe K M) n) k = shn K n (delta K) k
  | 0, k, hk => nth_tab K M _ k hk
  | n + 1, k, hk => by
    show nth K M ((TR K M).mul (Frobenius.pw (TR K M) (qe K M) n) (qe K M)) k = sR K (shn K n (delta K)) k
    rw [(TR K M).mul_comm, nth_qmul K M _ k hk]
    cases k with
    | zero => rfl
    | succ k => exact nth_pw n k (Nat.lt_of_succ_lt hk)

theorem qe_nil : Frobenius.pw (TR K M) (qe K M) M = (TR K M).zero :=
  tup_ext K M _ _ (fun k hk => by
    rw [nth_pw K M M k hk, shn_lt K M _ k hk]
    exact (nth_tab K M (fun _ => K.zero) k hk).symm)

end Trunc

#print axioms Trunc.shn_lt
#print axioms Trunc.shn_ge
#print axioms Trunc.nth_qmul
#print axioms Trunc.nth_pw
#print axioms Trunc.qe_nil
