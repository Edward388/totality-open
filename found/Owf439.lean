/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 439. found/Owf439 -- arithmetic for the closing theorem
  (T332, Liu--Pass forward for general one-way functions, B6-f 22).

    * lay_fib: an input in layer j has more than 2^j points in its fibre;
    * high_ok: with no heavy fibre (Owf418.no_heavy) and a nonempty layer jn,
      2^jn (cH(n) + 2) <= 2^n (the hypothesis of Owf432.K_le);
    * g0_ex: a guess word of lgC n bits with value K, for K <= n + 1;
    * qF, fin_arith: from the summed layer bound 2^e 57 (#layer R) <= 64 (254 #err) with
      2^n <= (n+1) #layer, R = 2^((n+1) n + r1), N = (n + ((n+1) n + (lgC n + r1))) + e,
      2^m <= 2 (N+1) 2^N and n, N <= m:  2^m + 1 <= #err (qF(m) + 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf438

namespace Found.Owf439

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf123 (lgC)
open Found.Owf364 (ql)

theorem lay_fib (f : List Bool -> List Bool) (n j : Nat) (x : List Bool) (h : ql f n j (f x) = true) :
    pow2 j < Found.Owf360.fib f n x :=
  Found.Owf360.lgS_low _ n 0 j (Found.Owf364.lay_of f n j x h) (Nat.zero_le j)

theorem high_ok (f : List Bool -> List Bool) (n jn : Nat) (c : PE)
    (hnh : forall x0 : List Bool, x0.length = n -> Found.Owf360.fib f n x0 * (pe c n + 2) <= pow2 n)
    (hc : pow2 n <= (n + 1) * count (fun x => ql f n jn (f x)) (allBits n)) :
    pow2 jn * (pe c n + 2) <= pow2 n := by
  have hpos : 1 <= count (fun x => ql f n jn (f x)) (allBits n) := by
    cases e : count (fun x => ql f n jn (f x)) (allBits n) with
    | zero =>
      rw [e, Nat.mul_zero] at hc
      exact absurd (Nat.le_trans (Found.Owf1.pow2_pos n) hc) (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have ⟨v, hv, hg⟩ := Found.Owf431.count_pos _ _ hpos
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (lay_fib f n jn v hg))) (hnh v (allBits_len n v hv))

theorem g0_ex (n K : Nat) (hK : K <= n + 1) :
    Exists fun g0 : List Bool => g0.length = lgC n /\ Found.Owf99.valB g0 = K :=
  Found.Owf99.exists_val (lgC n) K (Nat.lt_of_le_of_lt hK (Found.Owf123.lgC_big n))

def qF : PE := .mul (.c 4) (.mul (.c 64) (.mul (.c 254) (.mul (.add .x (.c 1)) (.mul (.add .x (.c 1)) (.add .x (.c 2))))))

theorem fin_arith (n e r1 lg c R E m N : Nat) (hc : pow2 n <= (n + 1) * c) (hR : R = pow2 ((n + 1) * n + r1))
    (hsum : pow2 e * (57 * (c * R)) <= 64 * (254 * E)) (hN : N = (n + ((n + 1) * n + (lg + r1))) + e)
    (hlg : pow2 lg <= 2 * (n + 2)) (hm : pow2 m <= 2 * (N + 1) * pow2 N) (hnm : n <= m) (hNm : N <= m) :
    pow2 m + 1 <= E * (pe qF m + 1) := by
  have eN : pow2 N = pow2 n * (pow2 ((n + 1) * n) * (pow2 lg * pow2 r1)) * pow2 e := by
    rw [hN, Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf5.pow2_add, Found.Owf5.pow2_add]
  rw [Found.Owf5.pow2_add] at hR
  have hpos := Found.Owf1.pow2_pos N
  rw [eN] at hpos hm
  rw [hR] at hsum
  generalize pow2 n = pn at hc hpos hm
  generalize pow2 ((n + 1) * n) = pA at hpos hm hsum
  generalize pow2 lg = pl at hlg hpos hm
  generalize pow2 r1 = pr at hpos hm hsum
  generalize pow2 e = pe' at hpos hm hsum
  generalize pow2 m = pm at hm
  have h2 : pe' * (c * (pA * pr)) <= 64 * (254 * E) := by
    have q1 : pe' * (57 * (c * (pA * pr))) = 57 * (pe' * (c * (pA * pr))) := by
      generalize c * (pA * pr) = Y
      lib_nat
    have q2 : pe' * (c * (pA * pr)) <= 57 * (pe' * (c * (pA * pr))) :=
      Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le 56)))
    exact Nat.le_trans q2 (Nat.le_trans (Nat.le_of_eq q1.symm) hsum)
  have h3 : pn * (pA * (pl * pr)) * pe' <= (n + 1) * (64 * (254 * E)) * (2 * (n + 2)) := by
    have a1 : pn * (pA * (pl * pr)) * pe' = (pn * (pe' * (pA * pr))) * pl := by
      lib_nat
    rw [a1]
    refine Nat.mul_le_mul ?_ hlg
    have a3 : (n + 1) * c * (pe' * (pA * pr)) = (n + 1) * (pe' * (c * (pA * pr))) := by lib_nat
    exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (Nat.le_trans (Nat.le_of_eq a3) (Nat.mul_le_mul_left (n + 1) h2))
  have h4 : pm <= 2 * (N + 1) * ((n + 1) * (64 * (254 * E)) * (2 * (n + 2))) :=
    Nat.le_trans hm (Nat.mul_le_mul_left _ h3)
  have h5 : 2 * (N + 1) * ((n + 1) * (64 * (254 * E)) * (2 * (n + 2))) <= E * pe qF m := by
    show _ <= E * (4 * (64 * (254 * ((m + 1) * ((m + 1) * (m + 2))))))
    have b1 : N + 1 <= m + 1 := Nat.succ_le_succ hNm
    have b2 : n + 1 <= m + 1 := Nat.succ_le_succ hnm
    have b3 : n + 2 <= m + 2 := Nat.add_le_add_right hnm 2
    have m1 : (N + 1) * ((n + 1) * (n + 2)) <= (m + 1) * ((m + 1) * (m + 2)) :=
      Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b3)
    generalize hc1 : (64 : Nat) = c1 at *
    generalize hc2 : (254 : Nat) = c2 at *
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left (4 * (c1 * (c2 * E))) m1) (Nat.le_of_eq ?_))
    · generalize N + 1 = A
      generalize n + 1 = B
      generalize n + 2 = C
      lib_nat
    · generalize (m + 1) * ((m + 1) * (m + 2)) = A
      lib_nat
  have hE : 1 <= E := by
    cases E with
    | zero =>
      have : pn * (pA * (pl * pr)) * pe' <= 0 := Nat.le_trans h3 (Nat.le_of_eq (by
        generalize (64 : Nat) = c1
        generalize (254 : Nat) = c2
        lib_nat))
      exact absurd (Nat.le_trans hpos this) (Nat.not_succ_le_zero 0)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans h4 h5) hE) (Nat.le_of_eq ?_)
  generalize pe qF m = Q
  lib_nat

end Found.Owf439

#print axioms Found.Owf439.lay_fib
#print axioms Found.Owf439.high_ok
#print axioms Found.Owf439.g0_ex
#print axioms Found.Owf439.fin_arith
