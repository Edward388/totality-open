/-
  lang/GzGen — T47, cycle 576: a centered alternating sum as a sum over j ∈ ℤ (HeckeMult.zl), for any shift-invariant g:
    g (N+1) (m+1) = g N m  ⇒  Σ_{m ≤ 2N} (−1)^m F(g N m) = (−1)^N Σ_{j ∈ zl N} (−1)^|j| F(G j),
  G (ofNat k) = g 0 k, G (negSucc k) = g (k+1) 0   (so G (m − N) = g N m).

    Gj, g_up, g_dn, Bg, gzg
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Gz

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (F : Nat → R) (g : Nat → Nat → Nat) (hg : ∀ N m, g (N + 1) (m + 1) = g N m)

def Gj (j : Int) : Nat :=
  match j with
  | Int.ofNat k => g 0 k
  | Int.negSucc k => g (k + 1) 0

include hg in
theorem g_up : ∀ N k, g N (N + k) = g 0 k
  | 0, k => by rw [Nat.zero_add]
  | N + 1, k => by rw [show N + 1 + k = (N + k) + 1 by lib_nat, hg, g_up N k]

include hg in
theorem g_dn : ∀ N k, g (N + k + 1) N = g (k + 1) 0
  | 0, k => by rw [Nat.zero_add]
  | N + 1, k => by rw [show N + 1 + k + 1 = (N + k + 1) + 1 by lib_nat, hg, g_dn N k]

def Bg (N : Nat) : R := YMChain.sumK K (fun j => K.mul (Frobenius.pw K (K.neg K.one) (Int.natAbs j)) (F (Gj g j))) (HeckeMult.zl N)

theorem Bg_succ (N : Nat) : Bg K F g (N + 1) =
    K.add (Bg K F g N) (K.add (K.mul (Frobenius.pw K (K.neg K.one) (N + 1)) (F (g 0 (N + 1))))
      (K.add (K.mul (Frobenius.pw K (K.neg K.one) (N + 1)) (F (g (N + 1) 0))) K.zero)) := by
  show YMChain.sumK K _ (HeckeMult.zl N ++ [Int.ofNat (N + 1), Int.negSucc N]) = _
  rw [YMChain.sumK_append]; rfl

include hg in
theorem gzg : ∀ N, es K (fun m => F (g N m)) (K.neg K.one) (2 * N + 1) = K.mul (Frobenius.pw K (K.neg K.one) N) (Bg K F g N)
  | 0 => by
    show K.add K.zero (K.mul (F (g 0 0)) K.one) = K.mul K.one (K.add (K.mul K.one (F (g 0 0))) K.zero); lib_ring
  | N + 1 => by
    have hc := es_congr K (fun m => F (g (N + 1) (m + 1))) (fun m => F (g N m)) (K.neg K.one)
      (fun m => congrArg F (hg N m)) (2 * N + 1)
    rw [show 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 by lib_nat, es_shift]
    show K.add (F (g (N + 1) 0)) (K.mul (K.neg K.one)
      (K.add (es K (fun m => F (g (N + 1) (m + 1))) (K.neg K.one) (2 * N + 1))
        (K.mul (F (g (N + 1) (2 * N + 1 + 1))) (Frobenius.pw K (K.neg K.one) (2 * N + 1))))) = _
    rw [hc, gzg N, Bg_succ]
    have e0 : g (N + 1) 0 = g (N + 1) 0 := rfl
    have e1 : g (N + 1) (2 * N + 1 + 1) = g 0 (N + 1) := by rw [show 2 * N + 1 + 1 = (N + 1) + (N + 1) by lib_nat, g_up g hg]
    have e2 : g (N + 1) 0 = Gj g (Int.negSucc N) := by show g (N + 1) 0 = g (N + 1) 0; rfl
    rw [e1, show Frobenius.pw K (K.neg K.one) (2 * N + 1) = K.mul (Frobenius.pw K (K.neg K.one) (2 * N)) (K.neg K.one) from rfl, pm_even]
    show _ = K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one))
      (K.add (Bg K F g N) (K.add (K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (F (g 0 (N + 1))))
        (K.add (K.mul (K.mul (Frobenius.pw K (K.neg K.one) N) (K.neg K.one)) (F (g (N + 1) 0))) K.zero)))
    have hs := pm_sq K N
    generalize Frobenius.pw K (K.neg K.one) N = s at hs ⊢
    generalize F (g 0 (N + 1)) = A
    generalize F (g (N + 1) 0) = B
    calc _ = K.add (K.add A B) (K.neg (K.mul s (Bg K F g N))) := by lib_ring
      _ = K.add (K.mul (K.add A B) (K.mul s s)) (K.neg (K.mul s (Bg K F g N))) := by rw [hs]; lib_ring
      _ = _ := by lib_ring

end QBinom

#print axioms QBinom.g_up
#print axioms QBinom.g_dn
#print axioms QBinom.Bg_succ
#print axioms QBinom.gzg
