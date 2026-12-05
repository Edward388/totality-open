/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 348. found/Owf348 -- the generator of a one-way permutation in RMN without law
  premises (T332, Liu--Pass forward in average form, 8).

  Owf28.hc_prg with the prediction law of Owf167 (PredLawU, proved in RMN) in place of PredLaw:
  the predictor's advice carries 1^n and the bit b0 (encPn), and its input f x ++ r has length
  n + n when f keeps lengths.  The hard-core bit comes from Owf184.gl_law_n and Owf27.gl.
    * hc_prgU: PermF f, |f u| = |u| and HardCore RMN encN f give the generator inequality for
      Ggl f n on 2n-bit seeds;
    * hc_owp: the same from StrongOWa RMN encN f and a staged computation of f.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf347

namespace Found.Owf348

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf26 (corrX)
open Found.Owf27 (predBit predX HardCore)
open Found.Owf28 (Ggl PermF sum_id prg_ar)
open Found.Owf155 (RMN)
open Found.Owf167 (encPn pred_law_n)
open Found.Owf212 (encN)

theorem hc_prgU (f : List Bool -> List Bool) (hp : PermF f) (hf : forall u, (f u).length = u.length)
    (hc : HardCore RMN encN f) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun s => acc RMN D (pe b n) (encN a (Ggl f n s))) (allBits (n + n)) * 2 * (pe e n + 2) <=
        count (fun u => acc RMN D (pe b n) (encN a u)) (allBits (n + n + 1)) * (pe e n + 2) + pow2 (n + n + 1) := by
  have ⟨P, eP, hP⟩ := pred_law_n (.add .x .x) D b
  let eH : PE := .add eP e
  have hmono : forall n, pe eP n <= pe eH n := fun n => Nat.le_add_right _ _
  have ⟨n0, hn0⟩ := hc P eH
  refine Exists.intro n0 (fun n hn a => ?_)
  let d : List Bool -> Bool := fun u => acc RMN D (pe b n) (encN a u)
  have hC : forall b0 : Bool,
      sumL (fun x => corrX n (predX RMN encN f P eH n (encPn n b0 a) x) x) (allBits n) =
        sumL (fun x => sumL (fun r => bv (!(xb (cond (xb (d (f x ++ (r ++ [false]))) (d (f x ++ (r ++ [true]))))
          (d (f x ++ (r ++ [true]))) b0) (ip x r)))) (allBits n)) (allBits n) := by
    intro b0
    refine sumL_congr_mem _ _ (allBits n) (fun x hx => ?_)
    show count (fun r => !(xb (predBit (RMN.run P (pe eH n) (encN (encPn n b0 a) (f x ++ r)))) (ip x r))) (allBits n) = _
    rw [<- sumL_bv]
    refine sumL_congr_mem _ _ (allBits n) (fun r hr => ?_)
    have hlen : (f x ++ r).length <= pe (.add .x .x) n := by
      rw [Found.Owf13.len_app', hf, allBits_len n x hx, allBits_len n r hr]
      exact Nat.le_refl _
    show bv (!(xb (predBit (RMN.run P (pe eH n) (enc (f x ++ r) (encPn n b0 a)))) (ip x r))) = _
    rw [hP eH hmono n a b0 (f x) r hlen]
    rfl
  have h0 := hn0 n hn (encPn n false a)
  have h1 := hn0 n hn (encPn n true a)
  rw [hC false] at h0
  rw [hC true] at h1
  have hs := sum_id f hp d n
  have hE : pe e n + 2 <= pe eH n + 2 := Nat.add_le_add_right (Nat.le_add_left _ _) 2
  have r := prg_ar _ _ _ _ _ _ _ hs hE h0 h1
  rw [Found.Owf5.pow2_add (n + n) 1, Found.Owf5.pow2_add n n]
  have e2 : pow2 1 = 2 := rfl
  rw [e2, Found.Owf5.mul_two' (pow2 n * pow2 n)]
  exact r

theorem hc_owp (f : List Bool -> List Bool) (hp : PermF f) (hf : forall u, (f u).length = u.length)
    (hw : Found.Owf27.StrongOWa RMN encN f) (Fs : List (List Found.Pnp20.Ins)) (cf : PE)
    (hFs : forall z, Found.Owf125.frun Fs (pe cf z.length) z = some (f z)) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a : List Bool,
      count (fun s => acc RMN D (pe b n) (encN a (Ggl f n s))) (allBits (n + n)) * 2 * (pe e n + 2) <=
        count (fun u => acc RMN D (pe b n) (encN a u)) (allBits (n + n + 1)) * (pe e n + 2) + pow2 (n + n + 1) :=
  hc_prgU f hp hf (Found.Owf27.gl RMN encN f hw (Found.Owf184.gl_law_n f Fs cf hFs)) D b e

end Found.Owf348

#print axioms Found.Owf348.hc_prgU
#print axioms Found.Owf348.hc_owp
