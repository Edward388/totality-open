/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 267. found/Owf267 -- the padded combined generator fools on every seed length
  (T332L, P5e padding).

  Gpad f w: with n = nOf (lenF f) |w|, apply the combined generator Gfin (Owf256) at Nb n with
  output length lenF n + 1 to the first lenF n bits and copy the rest (w ++ [false] when |w| is
  below lenF 0).  For every distinguisher D with fuel pe b and every polynomial e, at every large
  seed length k:
      cntGa (Gpad f) D b k a * 2 * (e(k) + 2) <= cntUa D b k a * (e(k) + 2) + 2^(k+1).
  The remaining bits w go into the advice of D' (Owf265.pad_law with index k); D' runs with the
  fixed fuel pe (b' o uP) (Nb n), above pe b' k since k < lenF (n+1) <= uP (Nb n) (Owf266);
  Owf262.fool_S at Nb n with e0 = e o uP; summed over w (Owf39.sum_le) as in Owf50.pad_all.
    * fin_eq: the closing power-of-two identity with atoms;
    * split_count: the count over seeds v ++ w as a sum over w (generic in the test);
    * GpadL (the threshold as a variable, so no proof step evaluates lenF f 0), Gpad, Gpad_app,
      len_Gfin, pad_fool.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf266

namespace Found.Owf267

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf6 (count_const)
open Found.Owf8 (sumL count_split)
open Found.Owf9 (cntGa cntUa)
open Found.Owf10 (sumL_bv sumL_congr mul_assoc')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf27 (StrongOWa)
open Found.Owf29 (mono_E)
open Found.Owf37 (tk dp len_app)
open Found.Owf39 (sum_le)
open Found.Owf41 (tk_app dp_app)
open Found.Owf48 (nOf nOf_ge nOf_le nOf_max)
open Found.Owf49 (ble_true_of_le)
open Found.Owf143 (encPQu)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf214 (Nb)
open Found.Owf256 (Gfin Gall)
open Found.Owf262 (tOf)
open Found.Owf266 (lenF uP lenF_ge)

def GpadL (L0 : Nat) (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  match Nat.ble L0 w.length with
  | true =>
    Gfin f (Nb (nOf (lenF f) w.length)) (tOf (Nb (nOf (lenF f) w.length))) (lenF f (nOf (lenF f) w.length) + 1)
        (tk (lenF f (nOf (lenF f) w.length)) w) ++
      dp (lenF f (nOf (lenF f) w.length)) w
  | false => w ++ [false]

def Gpad (f : List Bool -> List Bool) (w : List Bool) : List Bool := GpadL (lenF f 0) f w

theorem GpadL_app (L0 : Nat) (f : List Bool -> List Bool) (v u : List Bool) (n : Nat)
    (h0 : L0 <= (v ++ u).length) (hn : nOf (lenF f) (v ++ u).length = n) (hv : v.length = lenF f n) :
    GpadL L0 f (v ++ u) = Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) v ++ u := by
  have hb : Nat.ble L0 (v ++ u).length = true := ble_true_of_le _ _ h0
  unfold GpadL
  rw [hb]
  show Gfin f (Nb (nOf (lenF f) (v ++ u).length)) (tOf (Nb (nOf (lenF f) (v ++ u).length)))
        (lenF f (nOf (lenF f) (v ++ u).length) + 1) (tk (lenF f (nOf (lenF f) (v ++ u).length)) (v ++ u)) ++
      dp (lenF f (nOf (lenF f) (v ++ u).length)) (v ++ u) = _
  rw [hn, <- hv, tk_app, dp_app]

theorem Gpad_app (f : List Bool -> List Bool) (v u : List Bool) (n : Nat)
    (h0 : lenF f 0 <= (v ++ u).length) (hn : nOf (lenF f) (v ++ u).length = n) (hv : v.length = lenF f n) :
    Gpad f (v ++ u) = Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) v ++ u :=
  GpadL_app (lenF f 0) f v u n h0 hn hv

theorem len_Gfin (f : List Bool -> List Bool) (N t l : Nat) (w : List Bool) : (Gfin f N t l w).length = l :=
  Found.Owf240.len_xorAll l _
    (Found.Owf253.allLen_outs (Gall f N t l) l (fun _ s => Found.Owf11.Gk_len _ l s) _ 0 w)

theorem split_count (L r : Nat) (P : List Bool -> Bool) (Q : List Bool -> List Bool -> Bool)
    (hPQ : forall v w, v.length = L -> w.length = r -> P (v ++ w) = Q w v) :
    count P (allBits (L + r)) = sumL (fun w => count (Q w) (allBits L)) (allBits r) := by
  rw [count_split r L, sumL_congr _ _ (fun s' => (sumL_bv _ _).symm) _, sumL_swap]
  refine sumL_congr_mem _ _ _ (fun w hw => ?_)
  rw [<- sumL_bv]
  refine sumL_congr_mem _ _ _ (fun v hv => ?_)
  show Found.Owf2.bv (P (v ++ w)) = Found.Owf2.bv (Q w v)
  rw [hPQ v w (allBits_len L v hv) (allBits_len r w hw)]

theorem fin_eq (L r : Nat) : Found.Owf2.bv true * pow2 r * pow2 (L + 1) = pow2 (L + r + 1) := by
  have e2 : L + r + 1 = (L + 1) + r := by lib_nat
  rw [e2, Found.Owf5.pow2_add (L + 1) r]
  show 1 * pow2 r * pow2 (L + 1) = pow2 (L + 1) * pow2 r
  generalize pow2 r = R
  generalize pow2 (L + 1) = P
  lib_nat

set_option maxHeartbeats 1000000 in
theorem pad_fool (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall k, n0 <= k -> forall a,
      (cntGa RMN encN (Gpad f) D b k a * 2) * (pe e k + 2) <= cntUa RMN encN D b k a * (pe e k + 2) + pow2 (k + 1) := by
  have ⟨D', b', hp⟩ := Found.Owf265.pad_law D b
  have ⟨n1, hn1⟩ := Found.Owf262.fool_S f hf Lf hlf cf hLf hw D' (comp b' (uP cf)) (comp e (uP cf))
  refine Exists.intro (lenF f n1 + n1 + lenF f 0) (fun k hk a => ?_)
  have h0 : lenF f 0 <= k := Nat.le_trans (Nat.le_add_left _ _) hk
  have hk1 : lenF f n1 <= k := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ n1) (Nat.le_add_right _ _)) hk
  have hk2 : n1 <= k := Nat.le_trans (Nat.le_trans (Nat.le_add_left n1 _) (Nat.le_add_right _ _)) hk
  have hge := nOf_ge (lenF f) k n1 hk1 hk2
  have hle := nOf_le (lenF f) k h0
  have hmax := nOf_max (lenF f) (lenF_ge f) k
  generalize hn : nOf (lenF f) k = n at hge hle hmax
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
  have hkU : k <= pe (uP cf) (Nb n) :=
    Nat.le_trans (Nat.le_of_lt hmax) (Found.Owf266.lenF_succ f Lf hlf cf hLf n)
  have hE : pe e k + 2 <= pe (comp e (uP cf)) (Nb n) + 2 := by
    rw [pe_comp]
    exact Nat.add_le_add_right (pe_mono _ _ hkU e) 2
  have hlaw : forall w u : List Bool, w.length = r -> u.length = lenF f n + 1 ->
      acc RMN D' (pe (comp b' (uP cf)) (Nb n)) (encN (encPQu k [] [] (enc w a)) u) =
        acc RMN D (pe b k) (encN a (u ++ w)) := by
    intro w u hwl hul
    refine hp k u w a _ ?_ ?_ ?_
    · rw [hul, <- hr]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) 1
    · rw [hwl, <- hr]
      exact Nat.le_add_left r _
    · rw [pe_comp]
      exact pe_mono _ _ hkU b'
  have hG : cntGa RMN encN (Gpad f) D b k a =
      sumL (fun w => count (fun v => acc RMN D' (pe (comp b' (uP cf)) (Nb n))
          (encN (encPQu k [] [] (enc w a)) (Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) v)))
        (allBits (lenF f n))) (allBits r) := by
    show count (fun s => acc RMN D (pe b k) (encN a (Gpad f s))) (allBits k) = _
    have ek : allBits k = allBits (lenF f n + r) := by rw [hr]
    rw [ek]
    refine split_count (lenF f n) r (fun s => acc RMN D (pe b k) (encN a (Gpad f s)))
      (fun w v => acc RMN D' (pe (comp b' (uP cf)) (Nb n))
        (encN (encPQu k [] [] (enc w a)) (Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) v))) (fun v w hvl hwl => ?_)
    have hlen : (v ++ w).length = k := by rw [len_app, hvl, hwl, hr]
    show acc RMN D (pe b k) (encN a (Gpad f (v ++ w))) = _
    rw [Gpad_app f v w n (Nat.le_trans h0 (Nat.le_of_eq hlen.symm)) ((congrArg (nOf (lenF f)) hlen).trans hn) hvl,
      hlaw w _ hwl (len_Gfin f _ _ _ v)]
  have hU : cntUa RMN encN D b k a =
      sumL (fun w => count (fun u => acc RMN D' (pe (comp b' (uP cf)) (Nb n)) (encN (encPQu k [] [] (enc w a)) u))
        (allBits (lenF f n + 1))) (allBits r) := by
    show count (fun u => acc RMN D (pe b k) (encN a u)) (allBits (k + 1)) = _
    have ek1 : allBits (k + 1) = allBits ((lenF f n + 1) + r) := by
      have e1 : k + 1 = (lenF f n + 1) + r := by
        rw [<- hr]
        generalize lenF f n = A
        lib_nat
      rw [e1]
    rw [ek1]
    refine split_count (lenF f n + 1) r (fun u => acc RMN D (pe b k) (encN a u))
      (fun w u => acc RMN D' (pe (comp b' (uP cf)) (Nb n)) (encN (encPQu k [] [] (enc w a)) u)) (fun u w hul hwl => ?_)
    show acc RMN D (pe b k) (encN a (u ++ w)) = _
    rw [hlaw w u hwl hul]
  have hsum := sum_le
    (fun w => count (fun v => acc RMN D' (pe (comp b' (uP cf)) (Nb n))
        (encN (encPQu k [] [] (enc w a)) (Gfin f (Nb n) (tOf (Nb n)) (lenF f n + 1) v))) (allBits (lenF f n)))
    (fun w => count (fun u => acc RMN D' (pe (comp b' (uP cf)) (Nb n)) (encN (encPQu k [] [] (enc w a)) u))
        (allBits (lenF f n + 1)))
    (2 * (pe (comp e (uP cf)) (Nb n) + 2)) (pe (comp e (uP cf)) (Nb n) + 2) (pow2 (lenF f n + 1))
    (fun w => by rw [<- mul_assoc']; exact hn1 n hge (encPQu k [] [] (enc w a))) (allBits r)
  rw [<- mul_assoc', count_const] at hsum
  rw [hG, hU]
  refine mono_E _ _ _ _ (pe (comp e (uP cf)) (Nb n) + 2) (Nat.le_trans hsum (Nat.le_of_eq ?_)) hE
  rw [<- hr, fin_eq (lenF f n) r]

end Found.Owf267

#print axioms Found.Owf267.GpadL_app
#print axioms Found.Owf267.Gpad_app
#print axioms Found.Owf267.len_Gfin
#print axioms Found.Owf267.split_count
#print axioms Found.Owf267.fin_eq
#print axioms Found.Owf267.pad_fool
