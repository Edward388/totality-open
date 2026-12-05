/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 43. found/Owf43 -- one-to-one one-way functions give generators (hashing form).

  For f injective with a hard-core bit, t+1 copies, a hash seed s of length m * Ls
  (Ls = (t+1)(L+n+1)) and output length m, the generator maps (s, x_i, r_i) to
      s ++ h_s(f x_1 r_1 <x_1,r_1> ... f x_(t+1) r_(t+1) <x_(t+1),r_(t+1)>).
    * H_ext: the hybrid count only depends on the test pointwise;
    * HashLaw: from a distinguisher D, a distinguisher reading (m, s) from its advice and
      calling D on s ++ h_s(w);
    * H_ideal: the ideal hybrid count is the bucket sum sum_y [D(s y)] N(s, y) of the flat source;
    * inj_gen: with E = e(n) + 2, K = 2^((2n+1)(t+1)) source size, M = 2^m, Hs = 2^(m Ls),
      U = #{(s, y) : D(s y)} and m + 2 ee <= (2n+1)(t+1),
        R * E * M * 2^ee <= K * U * E * 2^ee + Hs * M * K * E + Hs * gap * M * 2^ee,
      where R counts the generator outputs accepted by D (with weight 2^(t+1)) and
      gap = (t+1) (2 * 4^n)^t (2 * 4^n). Divided by Hs M K E 2^ee:
        Pr[D(G)] <= Pr[D(U)] + 2^(-ee) + (t+1)/E.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf42

namespace Found.Owf43

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mulR)
open Found.Owf10 (sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf27 (HardCore)
open Found.Owf28 (PredLaw)
open Found.Owf33 (N)
open Found.Owf36 (img InjOn)
open Found.Owf37 (pad)
open Found.Owf39 (H sw pw sum_le)
open Found.Owf40 (realB idealB CopyLaw copy_dist)
open Found.Owf41 (H_congr ideal_eq ideal_flat)
open Found.Owf42 (bucket lhl_lin)

theorem H_ext (d d' : List Bool -> Bool) (hd : forall w, d w = d' w) (S I : List (List Bool)) (i j : Nat) :
    H d S I i j = H d' S I i j := by
  show pow2 i * sumL (fun p => sumL (fun q => bv (d (p ++ q))) (sw I j)) (pw S i) =
    pow2 i * sumL (fun p => sumL (fun q => bv (d' (p ++ q))) (sw I j)) (pw S i)
  rw [sumL_congr _ _ (fun p => sumL_congr _ _ (fun q => by rw [hd]) (sw I j)) (pw S i)]

def HashLaw (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encS : Nat -> List Bool -> List Bool -> List Bool) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D2 : M.Prog => Exists fun b2 : PE =>
    forall n m s a w, acc M D2 (pe b2 n) (encA (encS m s a) w) = acc M D (pe b n) (encA a (s ++ rT m w s))

theorem H_zero (d : List Bool -> Bool) (S I : List (List Bool)) (j : Nat) :
    H d S I 0 j = sumL (fun q => bv (d q)) (sw I j) := by
  show 1 * (0 + sumL (fun q => bv (d ([] ++ q))) (sw I j)) = _
  rw [Nat.one_mul, Nat.zero_add]
  rfl

/-- The ideal hybrid count is a bucket sum of the flat source. -/
theorem H_ideal (f : List Bool -> List Bool) (n L t m : Nat) (hi : InjOn f n)
    (hlf : forall x, x.length = n -> (f x).length = L) (T : List Bool -> Bool) (s : List Bool)
    (hs : s.length = m * ((t + 1) * (L + (n + 1)))) :
    H (fun w => T (rT m w s)) (realB f n) (idealB f n) 0 (t + 1) =
      sumL (fun y => bv (T y) * N m (sw (img (pad f n) (allBits (n + (n + 1)))) (t + 1)) s y) (allBits m) := by
  rw [H_congr _ _ _ _ (fun h => ideal_eq f n h), H_zero]
  have ⟨_, _, hl⟩ := ideal_flat f n L hi hlf (t + 1)
  exact bucket m _ _ hl s hs T

theorem final_ar (R I0 U K E M P Hs Mk g : Nat) (h1 : R * E <= I0 * E + Hs * g)
    (h2 : I0 * M * P <= U * K * P + Hs * M * K) (hMk : Mk = M) :
    R * E * Mk * P <= K * U * E * P + Hs * Mk * K * E + Hs * g * Mk * P := by
  rw [hMk]
  have t1 := Nat.mul_le_mul_right (M * P) h1
  have t2 := Nat.mul_le_mul_right E h2
  have e1 : (I0 * E + Hs * g) * (M * P) = I0 * M * P * E + Hs * g * M * P := by lib_nat
  rw [e1] at t1
  have t3 := Nat.le_trans t1 (Nat.add_le_add_right t2 _)
  have e2 : R * E * (M * P) = R * E * M * P := by lib_nat
  have e3 : (U * K * P + Hs * M * K) * E + Hs * g * M * P = K * U * E * P + Hs * M * K * E + Hs * g * M * P := by
    lib_nat
  rw [e2, e3] at t3
  exact t3

/-- One-to-one one-way functions with a hard-core bit give a hashing generator. -/
theorem inj_gen (M : OM) (encA : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hi : forall n, InjOn f n) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hc : HardCore M encA f) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ) (hhl : HashLaw M encA encS)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m ee : Nat),
      pow2 m * pow2 (2 * ee) <= Nat.pow (pow2 (n + (n + 1))) (t + 1) ->
      sumL (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) (t + 1) 0)
          (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 m * pow2 ee <=
        Nat.pow (pow2 (n + (n + 1))) (t + 1) *
            sumL (fun s => sumL (fun y => bv (acc M D (pe b n) (encA a (s ++ y)))) (allBits m))
              (allBits (m * ((t + 1) * (Lf n + (n + 1))))) * (pe e n + 2) * pow2 ee +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) * pow2 m * Nat.pow (pow2 (n + (n + 1))) (t + 1) * (pe e n + 2) +
          pow2 (m * ((t + 1) * (Lf n + (n + 1)))) *
              ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n))) *
            pow2 m * pow2 ee := by
  cases hhl D b with
  | intro D2 h2 =>
    cases h2 with
    | intro b2 h2 =>
      cases copy_dist M encA f encPQ hc hl hcl D2 b2 e with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn a t m ee hK => ?_)
        let Ls := (t + 1) * (Lf n + (n + 1))
        let src := sw (img (pad f n) (allBits (n + (n + 1)))) (t + 1)
        let T : List Bool -> List Bool -> Bool := fun s y => acc M D (pe b n) (encA a (s ++ y))
        have ⟨hF, hsz, hlen⟩ := ideal_flat f n (Lf n) (hi n) (hlf n) (t + 1)
        -- step 1: per seed, the copy hybrid
        have h1 := sum_le
          (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) (t + 1) 0)
          (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) 0 (t + 1))
          (pe e n + 2) (pe e n + 2)
          ((t + 1) * (Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n)))
          (fun s => by
            have c := hn0 n hn (encS m s a) t
            rw [H_ext _ (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (fun w => h2 n m s a w),
              H_ext _ (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (fun w => h2 n m s a w)] at c
            exact c)
          (allBits (m * Ls))
        have ec : count (fun _ => true) (allBits (m * Ls)) = pow2 (m * Ls) := by
          rw [Found.Owf6.count_const]
          exact Nat.one_mul _
        rw [ec] at h1
        -- step 2: the ideal side is a bucket sum
        have eI : sumL (fun s => H (fun w => acc M D (pe b n) (encA a (s ++ rT m w s))) (realB f n) (idealB f n) 0 (t + 1))
              (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y) * N m src s y) (allBits m)) (allBits (m * Ls)) :=
          sumL_congr_mem _ _ _ (fun s hs => H_ideal f n (Lf n) t m (hi n) (hlf n) (fun y => T s y) s (allBits_len _ s hs))
        rw [eI] at h1
        -- step 3: the leftover hash lemma
        have h3 := lhl_lin m Ls ee src hlen hF (by rw [hsz]; exact hK) T
        rw [hsz] at h3
        have eA : sumL (fun s => sumL (fun y => bv (T s y) * (N m src s y * pow2 m)) (allBits m)) (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y) * N m src s y) (allBits m)) (allBits (m * Ls)) * pow2 m := by
          rw [← sumL_mulR]
          refine sumL_congr _ _ (fun s => ?_) _
          rw [← sumL_mulR]
          exact sumL_congr _ _ (fun y => (Found.Owf10.mul_assoc' _ _ _).symm) _
        have eB : sumL (fun s => sumL (fun y => bv (T s y) * Nat.pow (pow2 (n + (n + 1))) (t + 1)) (allBits m)) (allBits (m * Ls)) =
            sumL (fun s => sumL (fun y => bv (T s y)) (allBits m)) (allBits (m * Ls)) * Nat.pow (pow2 (n + (n + 1))) (t + 1) := by
          rw [← sumL_mulR]
          exact sumL_congr _ _ (fun s => (sumL_mulR _ _ _)) _
        rw [eA, eB] at h3
        exact final_ar _ _ _ _ _ _ _ _ _ _ h1 h3 rfl

end Found.Owf43

#print axioms Found.Owf43.H_ext
#print axioms Found.Owf43.H_zero
#print axioms Found.Owf43.H_ideal
#print axioms Found.Owf43.final_ar
#print axioms Found.Owf43.inj_gen
