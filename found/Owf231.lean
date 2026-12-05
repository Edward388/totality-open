/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 231. found/Owf231 -- the hybrid argument with a bounded hybrid law (T332L, the
  general generator, P5c 4).

  HybLawN: for every D there is D' with D'(encR n j r a, u) = D(a, r ++ head u :: Gk j (tail u))
  only when j + 1 + |r| <= pe L n and |u| = n + 1; the advice holds n and j, so the law can be
  proved in a concrete model (Owf232). pairN, chainN, stretch_prgN: Owf9.pair, Owf10.chain and
  Owf10.stretch_prg under this law, for the stretch pe L n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf10

namespace Found.Owf231

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (mapC allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_app count_mapC)
open Found.Owf3 (acc add_mul')
open Found.Owf8 (sumL sumL_app sumL_mapC sumL_le_const len_allBits)
open Found.Owf9 (Gk hd tl hyb PRGa cntGa cntUa app_snoc sum_snoc sumL_mono sumL_mulR sumL_add sumL_const)
open Found.Owf10 (mul_assoc' mul_comm' pow_step hyb_top hyb_bot cancel)

def HybLawN (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (encR : Nat -> Nat -> List Bool -> List Bool -> List Bool) (L : PE) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D' : M.Prog => Exists fun b' : PE =>
    forall n j r a u, j + 1 + r.length <= pe L n -> u.length = n + 1 ->
      acc M D' (pe b' n) (encA (encR n j r a) u) = acc M D (pe b n) (encA a (r ++ hd u :: Gk G j (tl u)))

theorem pairN (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (encR : Nat -> Nat -> List Bool -> List Bool -> List Bool) (L : PE) (hp : PRGa M encA G) (hl : HybLawN M encA G encR L)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a i j, i + (j + 1) <= pe L n ->
      hyb M encA G D b n a i (j + 1) * 2 * (pe e n + 2) <=
        hyb M encA G D b n a (i + 1) j * (pe e n + 2) + pow2 i * pow2 (n + 1) := by
  cases hl D b with
  | intro D' h' =>
    cases h' with
    | intro b' hD' =>
      cases hp.fool D' b' e with
      | intro n0 hn =>
        refine Exists.intro n0 (fun n hn0 a i j hij => ?_)
        let E := pe e n + 2
        let cG : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G (j + 1) s))) (allBits n)
        let cU : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G j s))) (allBits n)
        have hr : forall r, r.length = i -> cG r * 2 * E <= (cU (r ++ [false]) + cU (r ++ [true])) * E + pow2 (n + 1) := by
          intro r hri
          have hjr : j + 1 + r.length <= pe L n := by
            rw [hri, Nat.add_comm (j + 1) i]
            exact hij
          have t := hn n hn0 (encR n j r a)
          have e1 : cntGa M encA G D' b' n (encR n j r a) = cG r := by
            show count _ (allBits n) = count _ (allBits n)
            refine Found.Owf3.count_ext_len n _ _ (fun s hs => ?_)
            rw [hD' n j r a (G s) hjr ((hp.stretch s).trans (congrArg (· + 1) hs))]
            rfl
          have e2 : cntUa M encA D' b' n (encR n j r a) = cU (r ++ [false]) + cU (r ++ [true]) := by
            show count _ (mapC false (allBits n) ++ mapC true (allBits n)) = _
            rw [count_app, count_mapC, count_mapC]
            show count _ (allBits n) + count _ (allBits n) = count _ (allBits n) + count _ (allBits n)
            refine addEq (Found.Owf3.count_ext_len n _ _ (fun s hs => ?_))
              (Found.Owf3.count_ext_len n _ _ (fun s hs => ?_))
            · rw [hD' n j r a (false :: s) hjr (congrArg (· + 1) hs), app_snoc]
              rfl
            · rw [hD' n j r a (true :: s) hjr (congrArg (· + 1) hs), app_snoc]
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


theorem chainN (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (E K : Nat)
    (hp : forall i j, i + (j + 1) <= K -> hyb M encA G D b n a i (j + 1) * 2 * E <=
      hyb M encA G D b n a (i + 1) j * E + pow2 i * pow2 (n + 1)) :
    forall m i, i + m <= K -> hyb M encA G D b n a i m * pow2 m * E <=
      hyb M encA G D b n a (i + m) 0 * E + m * pow2 (i + n + m) := by
  intro m
  induction m with
  | zero =>
    intro i _
    show hyb M encA G D b n a i 0 * 1 * E <= hyb M encA G D b n a i 0 * E + 0 * pow2 (i + n + 0)
    rw [Nat.mul_one]
    exact Nat.le_add_right _ _
  | succ m ih =>
    intro i him
    have h1 : hyb M encA G D b n a i (m + 1) * pow2 (m + 1) * E =
        hyb M encA G D b n a i (m + 1) * 2 * E * pow2 m := by
      rw [mul_assoc', mul_assoc', mul_assoc']
      refine congrArg (hyb M encA G D b n a i (m + 1) * ·) ?_
      show (pow2 m + pow2 m) * E = 2 * (E * pow2 m)
      rw [mul_comm' 2 (E * pow2 m), Found.Owf5.mul_two', mul_comm' E (pow2 m), add_mul']
    rw [h1]
    have h2 := Nat.mul_le_mul_right (pow2 m) (hp i m him)
    rw [add_mul', pow_step] at h2
    refine Nat.le_trans h2 ?_
    have h3 : hyb M encA G D b n a (i + 1) m * E * pow2 m = hyb M encA G D b n a (i + 1) m * pow2 m * E := by
      rw [mul_assoc', mul_comm' E, ← mul_assoc']
    rw [h3]
    refine Nat.le_trans (Nat.add_le_add_right (ih (i + 1) (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm 1 m])) him)) _) ?_
    have e1 : i + 1 + m = i + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
    have e2 : i + 1 + n + m = i + n + (m + 1) := by
      rw [Nat.add_assoc i 1 n, Nat.add_comm 1 n, ← Nat.add_assoc, Nat.add_assoc (i + n) 1 m, Nat.add_comm 1 m]
    rw [e1, e2, Nat.add_assoc, add_mul', Nat.one_mul]
    exact Nat.le_refl _

theorem stretch_prgN (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (encR : Nat -> Nat -> List Bool -> List Bool -> List Bool) (L : PE) (hp : PRGa M encA G)
    (hl : HybLawN M encA G encR L) (n1 : Nat) (hL : forall n, n1 <= n -> 1 <= pe L n) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      count (fun s => acc M D (pe b n) (encA a (Gk G (pe L n) s))) (allBits n) * pow2 (pe L n) * (pe e n + 2) <=
        count (fun u => acc M D (pe b n) (encA a u)) (allBits (pe L n)) * pow2 n * (pe e n + 2) +
          pow2 (n + pe L n) := by
  cases pairN M encA G encR L hp hl D b (PE.mul L (PE.add e (PE.c 2))) with
  | intro n0 hn =>
    refine Exists.intro (n0 + n1) (fun n hn01 a => ?_)
    have h0 : n0 <= n := Nat.le_trans (Nat.le_add_right n0 n1) hn01
    have h1 : n1 <= n := Nat.le_trans (Nat.le_add_left n1 n0) hn01
    have hc := chainN M encA G D b n a _ (pe L n) (fun i j hij => hn n h0 a i j hij) (pe L n) 0 (Nat.le_of_eq (Nat.zero_add _))
    rw [hyb_top, Nat.zero_add (pe L n), hyb_bot, Nat.zero_add n] at hc
    exact cancel _ _ _ (pe L n) (pe e n + 2) (hL n h1) hc

end Found.Owf231

#print axioms Found.Owf231.pairN
#print axioms Found.Owf231.chainN
#print axioms Found.Owf231.stretch_prgN
