/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 233. found/Owf233 -- the hybrid argument at one seed length (T332L, the general
  generator, P5c 6).

  The candidate generators fool only at their own seed lengths (the good index depends on n), so
  the hybrid argument is stated for one n: if D' turns D on hybrids into D on (advice, u) for
  j + 1 + |r| <= K (the law at n) and G fools D' at n against every advice with slack E, the
  hybrid steps hold at n (pair_at); with K = l and E = l F + 2 the l-fold stretch fools D at n
  with slack F (stretch_at).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf231

namespace Found.Owf233

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (mapC allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_app count_mapC)
open Found.Owf3 (acc add_mul')
open Found.Owf8 (sumL sumL_app sumL_mapC sumL_le_const len_allBits)
open Found.Owf9 (Gk hd tl hyb cntGa cntUa app_snoc sum_snoc sumL_mono sumL_mulR sumL_add sumL_const)
open Found.Owf10 (hyb_top hyb_bot cancel)
open Found.Owf231 (chainN)

theorem pair_at (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (hst : forall s, (G s).length = s.length + 1)
    (encR : Nat -> List Bool -> List Bool -> List Bool) (D D' : M.Prog) (b b' : PE) (n K E : Nat)
    (hD' : forall j r a u, j + 1 + r.length <= K -> u.length = n + 1 ->
      acc M D' (pe b' n) (encA (encR j r a) u) = acc M D (pe b n) (encA a (r ++ hd u :: Gk G j (tl u))))
    (hf : forall a', cntGa M encA G D' b' n a' * 2 * E <= cntUa M encA D' b' n a' * E + pow2 (n + 1)) :
    forall a i j, i + (j + 1) <= K ->
      hyb M encA G D b n a i (j + 1) * 2 * E <=
        hyb M encA G D b n a (i + 1) j * E + pow2 i * pow2 (n + 1) := by
        intro a i j hij
        let cG : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G (j + 1) s))) (allBits n)
        let cU : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G j s))) (allBits n)
        have hr : forall r, r.length = i -> cG r * 2 * E <= (cU (r ++ [false]) + cU (r ++ [true])) * E + pow2 (n + 1) := by
          intro r hri
          have hjr : j + 1 + r.length <= K := by
            rw [hri, Nat.add_comm (j + 1) i]
            exact hij
          have t := hf (encR j r a)
          have e1 : cntGa M encA G D' b' n (encR j r a) = cG r := by
            show count _ (allBits n) = count _ (allBits n)
            refine Found.Owf3.count_ext_len n _ _ (fun s hs => ?_)
            rw [hD' j r a (G s) hjr ((hst s).trans (congrArg (· + 1) hs))]
            rfl
          have e2 : cntUa M encA D' b' n (encR j r a) = cU (r ++ [false]) + cU (r ++ [true]) := by
            show count _ (mapC false (allBits n) ++ mapC true (allBits n)) = _
            rw [count_app, count_mapC, count_mapC]
            show count _ (allBits n) + count _ (allBits n) = count _ (allBits n) + count _ (allBits n)
            refine addEq (Found.Owf3.count_ext_len n _ _ (fun s hs => ?_))
              (Found.Owf3.count_ext_len n _ _ (fun s hs => ?_))
            · rw [hD' j r a (false :: s) hjr (congrArg (· + 1) hs), app_snoc]
              rfl
            · rw [hD' j r a (true :: s) hjr (congrArg (· + 1) hs), app_snoc]
              rfl
          rw [e1, e2] at t
          exact t
        have hs := sumL_mono (fun r => cG r * 2 * E) (fun r => (cU (r ++ [false]) + cU (r ++ [true])) * E + pow2 (n + 1))
          (allBits i) (fun r hr' => hr r (Found.Pnp8.allBits_len i r hr'))
        rw [sumL_add, sumL_mulR, sumL_mulR, sumL_mulR, ← sum_snoc cU i] at hs
        refine Nat.le_trans hs (Nat.add_le_add_left ?_ _)
        have t := sumL_const (pow2 (n + 1)) (allBits i)
        rw [len_allBits] at t
        exact t
where
  addEq {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by rw [h1, h2]



theorem stretch_at (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (hst : forall s, (G s).length = s.length + 1)
    (encR : Nat -> List Bool -> List Bool -> List Bool) (D D' : M.Prog) (b b' : PE) (n l F : Nat) (hl : 1 <= l)
    (hD' : forall j r a u, j + 1 + r.length <= l -> u.length = n + 1 ->
      acc M D' (pe b' n) (encA (encR j r a) u) = acc M D (pe b n) (encA a (r ++ hd u :: Gk G j (tl u))))
    (hf : forall a', cntGa M encA G D' b' n a' * 2 * (l * F + 2) <= cntUa M encA D' b' n a' * (l * F + 2) + pow2 (n + 1))
    (a : List Bool) :
    count (fun s => acc M D (pe b n) (encA a (Gk G l s))) (allBits n) * pow2 l * F <=
      count (fun u => acc M D (pe b n) (encA a u)) (allBits l) * pow2 n * F + pow2 (n + l) := by
  have hc := chainN M encA G D b n a (l * F + 2) l
    (fun i j hij => pair_at M encA G hst encR D D' b b' n l (l * F + 2) hD' hf a i j hij) l 0 (Nat.le_of_eq (Nat.zero_add l))
  rw [hyb_top, Nat.zero_add l, hyb_bot, Nat.zero_add n] at hc
  exact cancel _ _ _ l F hl hc

end Found.Owf233

#print axioms Found.Owf233.pair_at
#print axioms Found.Owf233.stretch_at
