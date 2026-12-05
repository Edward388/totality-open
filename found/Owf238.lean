/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 238. found/Owf238 -- the XOR law in RMN (T332L, the general generator, P5d 2).

  rT m [true, true] (y ++ w) = y xor w when |y| = |w| = m (rT_xor), and the map
  enc w (enc y []) to that value is computed with the block XOR stage (cf_xorP, Owf224.cf_rT).
  By Owf234.law_adv: D'' reading enc w (encPQu n [] [] (enc y a)) acts as D on
  enc (y xor w) a whenever |y| = |w| <= pe c n (xor_law).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf237

namespace Found.Owf238

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf19 (xorL)
open Found.Owf20 (rT zs take_mem drop_mem)
open Found.Owf143 (encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono IsE cf_fst IsE2 cf_app)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (sndF appF cf_snd)
open Found.Owf222 (IsP cf_cons cf_len)
open Found.Owf224 (IsRT cf_rT)
open Found.Owf227 (consF consF_val appF_val)

theorem take_self (m : Nat) (w : List Bool) (h : w.length = m) : List.take m w = w := by
  have t := take_mem m w [] h
  rw [Found.Owf125.app_nil'] at t
  exact t

theorem rT_xor (y w : List Bool) (m : Nat) (hy : y.length = m) (hw : w.length = m) :
    rT m [true, true] (y ++ w) = xorL y w := by
  show xorL (List.take m (y ++ w)) (xorL (List.take m (List.drop m (y ++ w))) (rT m [] (List.drop m (List.drop m (y ++ w))))) = _
  rw [take_mem m y w hy, drop_mem m y w hy, take_self m w hw]
  show xorL y (xorL w (zs m)) = xorL y w
  rw [Found.Owf146.xorL_zs_r m w (Nat.le_of_eq hw)]

def QX (z : List Bool) : Prop := Exists fun w => Exists fun y => z = enc w (enc y []) /\ w.length = y.length

def xM (z : List Bool) : List Bool := tr (sndF z).length
def xT (z : List Bool) : List Bool := tr (pe (.c 2) (tr z.length).length)
def xS (z : List Bool) : List Bool := appF (enc (sndF z) (enc (fE z) []))
def xIn (z : List Bool) : List Bool := consF (enc (xM z) (enc (enc (xT z) (enc (xS z) [])) []))
def xorP (z : List Bool) : List Bool := rT (fE (xIn z)).length (fE (sE (xIn z))) (fE (sE (sE (xIn z))))

theorem xIn_val (z : List Bool) : xIn z = enc (tr (sndF z).length) (enc [true, true] (enc (xS z) [])) := by
  show consF (enc (xM z) (enc (enc (xT z) (enc (xS z) [])) [])) = _
  rw [consF_val]
  rfl

theorem xorP_val (w y : List Bool) (h : w.length = y.length) : xorP (enc w (enc y [])) = xorL y w := by
  have hs : sndF (enc w (enc y [])) = y := by
    show fE (sE (enc w (enc y []))) = y
    rw [sE_enc, fE_enc]
  have hx : xS (enc w (enc y [])) = y ++ w := by
    show appF (enc (sndF (enc w (enc y []))) (enc (fE (enc w (enc y []))) [])) = _
    rw [hs, fE_enc, appF_val]
  show rT (fE (xIn (enc w (enc y [])))).length (fE (sE (xIn (enc w (enc y []))))) (fE (sE (sE (xIn (enc w (enc y [])))))) = _
  rw [xIn_val, hs, hx, fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len]
  exact rT_xor y w y.length rfl h

set_option maxHeartbeats 0 in
theorem cf_xorP : CompF QX xorP := by
  have pE : forall z, QX z -> IsE z := fun z h => by
    have ⟨w, y, hz, _⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, QX z -> IsE2 z := fun z h => by
    have ⟨w, y, hz, _⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have cW : CompF QX fE := cf_mono IsE QX fE cf_fst pE
  have cY : CompF QX sndF := cf_mono IsE2 QX _ cf_snd pE2
  have cM : CompF QX xM := cf_comp QX (fun _ => True) sndF (fun z => tr z.length) cY (cf_len _) (fun _ _ => True.intro)
  have cT : CompF QX xT := cf_comp QX IsU (fun z => tr z.length) _ (cf_len QX) (cf_poly (.c 2))
    (fun z _ => Exists.intro _ rfl)
  have cS : CompF QX xS := cf_comp QX IsE2 _ appF (cf_pair QX sndF fE cY cW) cf_app
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cIn : CompF QX xIn := cf_comp QX IsP _ consF (cf_pair QX xM _ cM (cf_pair QX xT xS cT cS)) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  exact cf_comp QX IsRT xIn _ cIn cf_rT (fun z _ => by
    rw [xIn_val]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))

theorem xor_law (c : PE) (D : RMN.Prog) (b : PE) :
    Exists fun D'' : RMN.Prog => Exists fun b'' : PE =>
      forall n y a w, y.length = w.length -> w.length <= pe c n ->
        Found.Owf3.acc RMN D'' (pe b'' n) (enc w (encPQu n [] [] (enc y a))) =
          Found.Owf3.acc RMN D (pe b n) (enc (xorL y w) a) := by
  have ⟨D'', b'', h⟩ := Found.Owf234.law_adv QX xorP cf_xorP c D b
  refine Exists.intro D'' (Exists.intro b'' (fun n y a w hyw hw => ?_))
  have e := h n w y a (Exists.intro w (Exists.intro y (And.intro rfl hyw.symm))) hw (Nat.le_trans (Nat.le_of_eq hyw) hw)
  rw [xorP_val w y hyw.symm] at e
  exact e

end Found.Owf238

#print axioms Found.Owf238.take_self
#print axioms Found.Owf238.rT_xor
#print axioms Found.Owf238.xIn_val
#print axioms Found.Owf238.xorP_val
#print axioms Found.Owf238.cf_xorP
#print axioms Found.Owf238.xor_law
