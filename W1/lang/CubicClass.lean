/-
  lang/CubicClass — T43, cycle 53: sums over 𝔽_p^× of functions constant on cubic classes.

  p = J + 2, g of order p − 1, F : 𝔽_p → ℤ with F(a t³) = F(a) for t ≠ 0. For p − 1 = 3N:
    pw_split     g^(3N + i) = g^i · (g^N)³
    group3       Σ_{k < 3N} F(g^k) = N (F(1) + F(g) + F(g²))
  With DLog.sum_split: Σ_a F(a) = F(0) + N (F(1) + F(g) + F(g²)).

  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.DLog
import W1.lang.CubicJacob
import W1.lib.Semi

namespace CubicClass

open FTAChain ZMod YMChain FiniteRecChain DLog

variable (J : Nat)

def cb (t : Zp (J + 1)) : Zp (J + 1) := (ring (J + 1)).mul t ((ring (J + 1)).mul t t)

theorem pw_split (g : Zp (J + 1)) (N i : Nat) :
    Frobenius.pw (ring (J + 1)) g (3 * N + i) = (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g i) (cb J (Frobenius.pw (ring (J + 1)) g N)) := by
  rw [show 3 * N + i = i + N * 3 by lib_nat, HasseCM.pw_add', ← TwoPower.pwpow]
  show (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g i) ((ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (ring (J + 1)).one (Frobenius.pw (ring (J + 1)) g N)) (Frobenius.pw (ring (J + 1)) g N))
    (Frobenius.pw (ring (J + 1)) g N)) = _
  unfold cb; lib_ring

theorem group3 (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg0 : g ≠ (ring (J + 1)).zero)
    (F : Zp (J + 1) → Int) (hF : ∀ a t, t ≠ (ring (J + 1)).zero → F ((ring (J + 1)).mul a (cb J t)) = F a) :
    ∀ N, sumK LibInt.intR F (pows J g (3 * N)) = Int.ofNat N * (F (ring (J + 1)).one + F g + F ((ring (J + 1)).mul g g))
  | 0 => by show (0 : Int) = 0 * _; lib_int
  | N + 1 => by
    show F (Frobenius.pw (ring (J + 1)) g (3 * N + 2)) + (F (Frobenius.pw (ring (J + 1)) g (3 * N + 1)) + (F (Frobenius.pw (ring (J + 1)) g (3 * N + 0))
      + sumK LibInt.intR F (pows J g (3 * N)))) = _
    have hgN := DLog.pw_ne_zero J hpr g hg0 N
    rw [pw_split J g N 2, pw_split J g N 1, pw_split J g N 0, hF _ _ hgN, hF _ _ hgN, hF _ _ hgN, group3 hpr g hg0 F hF N]
    have e2 : Frobenius.pw (ring (J + 1)) g 2 = (ring (J + 1)).mul g g := by
      show (ring (J + 1)).mul ((ring (J + 1)).mul (ring (J + 1)).one g) g = _; rw [(ring (J + 1)).one_mul]
    have e1 : Frobenius.pw (ring (J + 1)) g 1 = g := (ring (J + 1)).one_mul g
    rw [e2, e1]
    show F ((ring (J + 1)).mul g g) + (F g + (F (ring (J + 1)).one + Int.ofNat N * (F (ring (J + 1)).one + F g + F ((ring (J + 1)).mul g g))))
      = (Int.ofNat N + 1) * (F (ring (J + 1)).one + F g + F ((ring (J + 1)).mul g g))
    lib_int

end CubicClass

#print axioms CubicClass.pw_split
#print axioms CubicClass.group3
