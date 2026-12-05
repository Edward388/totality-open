/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 180. found/Owf180 -- the decoder's predictor bit is the predictor's bit, and its
  test is the comparison of f (T332L, the Goldreich--Levin law, 13).

  The compiled predictor IP = CompN P e on the query input enc (enc (f x ++ w) a') (1^n), with
  a' = tk (pe e n + 1) advP and a clock above bndN, gives predX on (advP, x, w): the stage reads
  only the first pe e n + 1 input bits (Owf141.frun_local, Owf166.pfx_eq). The compiled test
  IF = CompN (stripP ++ Fs) cg, where Fs computes f within pe cf |z| steps, gives
  beqL (f z) fx on every candidate z of length at most n.
    * pb_link: pbM = predX;
    * ok_link: okM = beqL (f z) fx.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf179

namespace Found.Owf180

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins revApp)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf125 (frun stripP strip_run)
open Found.Owf132 (CompN bndN compN_eq)
open Found.Owf139 (frun_le)
open Found.Owf155 (RMN)
open Found.Owf177 (pbM okM)
open Found.Owf179 (Sof pbM_eq okM_eq)

theorem pb_link (P : RMN.Prog) (e : PE) (f : List Bool -> List Bool) (n m : Nat) (advP x w : List Bool)
    (hm : bndN (P.1 :: P.2).length e n (enc (f x ++ w) (Found.Owf141.tk (pe e n + 1) advP)).length <= m) :
    pbM (CompN (P.1 :: P.2) e) m (revApp (Sof (Found.Owf141.tk (pe e n + 1) advP) n) []) (revApp (f x) []) w =
      Found.Owf27.predX RMN (fun a u => enc u a) f P e n advP x w := by
  rw [pbM_eq, compN_eq (P.1 :: P.2) e n _ m hm]
  have h : Found.Owf141.tk (pe e n + 1) (enc (f x ++ w) (Found.Owf141.tk (pe e n + 1) advP)) =
      Found.Owf141.tk (pe e n + 1) (enc (f x ++ w) advP) :=
    (Found.Owf158.tk_eq _ _).trans ((Found.Owf166.pfx_eq (pe e n + 1) advP (f x ++ w)).trans
      (Found.Owf158.tk_eq _ _).symm)
  show Found.Owf27.predBit (frun (P.1 :: P.2) (pe e n) (enc (f x ++ w) (Found.Owf141.tk (pe e n + 1) advP))) =
    Found.Owf27.predBit (frun (P.1 :: P.2) (pe e n) (enc (f x ++ w) advP))
  rw [Found.Owf141.frun_local P.1 P.2 (pe e n) _ _ h]

theorem ok_link (Fs : List (List Ins)) (cf cg : PE) (f : List Bool -> List Bool)
    (hFs : forall z, frun Fs (pe cf z.length) z = some (f z)) (n m : Nat) (a fx z : List Bool)
    (hz : z.length <= n) (hcf : pe cf n <= pe cg n) (h7 : 7 * n + 3 <= pe cg n)
    (hm : bndN (stripP ++ Fs).length cg n (enc z a).length <= m) :
    okM (CompN (stripP ++ Fs) cg) m (revApp (Sof a n) []) (revApp fx []) z = beqL (f z) fx := by
  rw [okM_eq, compN_eq (stripP ++ Fs) cg n _ m hm]
  have h7' : 7 * z.length + 3 <= pe cg n :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hz) 3) h7
  rw [strip_run Fs (pe cg n) z a h7']
  rw [frun_le Fs _ _ z (f z) (hFs z) (Nat.le_trans (pe_mono _ _ hz cf) hcf)]
  rfl

end Found.Owf180

#print axioms Found.Owf180.pb_link
#print axioms Found.Owf180.ok_link
