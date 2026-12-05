/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 289. found/Owf289 -- the inversion distinguisher with advice in RMN (T332L, PRG to
  OWF in RMN).

  For G computed by a stage list pf within pe eG (Comp form) with |G s| = |s| + 1 and an inverter
  A with budget eA, the RMN program
    (IdS, Fp ++ [CompP A eA, Ref, CompP pf eG, EqS])
  with advice map encR n a = tk (pe eA n + 1) a accepts encN (encR n a) u (|u| = n + 1) exactly
  when A on encN a u at fuel pe eA n returns y with G y = u (dist_eq): the identity stage, the
  computed front map z = enc u a' |-> enc (1^n) (enc z u) (Fp, from Owf274/275), then the stages
  of Owf138 (Owf136.compP_eq, Owf137.ref_res, eqs_res); A reads only the first pe eA n + 1 input
  bits (Owf155.run_local, Owf232.tk_tail).  So DistLawA holds in RMN (dist_law_rmn).
    * frontF, cf_front, front_val, sum6, dist_eq, dist_law_rmn.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf288

namespace Found.Owf289

open Found.Pnp3 (PE pe pe_mono comp pe_comp)
open Found.Pnp4 (enc)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL)
open Found.Owf3 (acc outHit)
open Found.Owf4 (resRM)
open Found.Owf9 (tl)
open Found.Owf141 (tk)
open Found.Owf124 (pick)
open Found.Owf125 (frun)
open Found.Owf136 (CompP bndP optP compP_eq)
open Found.Owf137 (Ref EqS refB eqB ref_res eqs_res)
open Found.Owf138 (bndP_mono refB_mono eqB_mono bndPP bndPP_pe refP eqP1 K X ad mu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf219 (fE sE fE_enc CompF cf_comp cf_ext IsE cf_fst)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tl2)
open Found.Owf288 (DistLawA)

/-- The front map: enc u a' |-> enc (1^(|u| - 1)) (enc z u). -/
def frontF (z : List Bool) : List Bool := enc (tl (tr (fE z).length)) (enc z (fE z))

set_option maxHeartbeats 0 in
theorem cf_front : CompF IsE frontF := by
  have cU : CompF IsE (fun z => tr (fE z).length) :=
    cf_comp IsE (fun _ => True) fE (fun y => tr y.length) cf_fst (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  exact cf_cons2 IsE _ _ (cf_tl2 IsE _ cU) (cf_cons2 IsE _ _ (Found.Owf219.cf_id IsE) cf_fst)

theorem front_val (n : Nat) (u a : List Bool) (hu : u.length = n + 1) :
    frontF (enc u a) = enc (tr n) (enc (enc u a) u) := by
  unfold frontF
  rw [fE_enc, hu, Found.Owf272.tl_tr]
  rfl

theorem sum6 (a b c d e f : Nat) :
    a <= a + b + c + d + e + f /\ b <= a + b + c + d + e + f /\ c <= a + b + c + d + e + f /\
    d <= a + b + c + d + e + f /\ e <= a + b + c + d + e + f /\ f <= a + b + c + d + e + f := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · exact Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_trans
      (Nat.le_add_right _ d) (Nat.le_trans (Nat.le_add_right _ e) (Nat.le_add_right _ f))))
  · exact Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_trans
      (Nat.le_add_right _ d) (Nat.le_trans (Nat.le_add_right _ e) (Nat.le_add_right _ f))))
  · exact Nat.le_trans (Nat.le_add_left c (a + b)) (Nat.le_trans
      (Nat.le_add_right _ d) (Nat.le_trans (Nat.le_add_right _ e) (Nat.le_add_right _ f)))
  · exact Nat.le_trans (Nat.le_add_left d (a + b + c)) (Nat.le_trans (Nat.le_add_right _ e) (Nat.le_add_right _ f))
  · exact Nat.le_trans (Nat.le_add_left e (a + b + c + d)) (Nat.le_add_right _ f)
  · exact Nat.le_add_left f (a + b + c + d + e)

/-- The length bound Y(n) = pe eA n + (2 (n + 1) + 2 + (pe eA n + 1)). -/
def yP (eA : PE) : PE := ad eA (ad (ad (mu (K 2) (ad X (K 1))) (K 2)) (ad eA (K 1)))
def idP : PE := ad (ad (mu (K 3) X) (K 1)) (ad (mu (K 3) X) (K 1))
def sP (kA kG : Nat) (eA eG cp : PE) : PE :=
  ad (ad (ad (ad (ad idP cp) (bndPP kA eA)) refP) (bndPP kG eG)) eqP1
def budP (kA kG : Nat) (eA eG cp : PE) : PE := comp (sP kA kG eA eG cp) (yP eA)

set_option maxHeartbeats 0 in
theorem dist_eq (G : List Bool -> List Bool) (pf : List (List Ins)) (eG : PE)
    (hpf : forall x, frun pf (pe eG x.length) x = some (G x)) (hst : forall s, (G s).length = s.length + 1)
    (A : RMN.Prog) (eA : PE) (Fp : List (List Ins)) (cp : PE)
    (hFp : forall z y, IsE z /\ y = frontF z -> frun Fp (pe cp z.length) z = some y)
    (n : Nat) (a u : List Bool) (hu : u.length = n + 1) :
    acc RMN (Found.Owf228.IdS, Fp ++ [CompP (A.1 :: A.2) eA, Ref, CompP pf eG, EqS])
        (pe (budP (A.1 :: A.2).length pf.length eA eG cp) n) (encN (tk (pe eA n + 1) a) u) =
      outHit G u (RMN.run A (pe eA n) (encN a u)) := by
  let a' := tk (pe eA n + 1) a
  let z := enc u a'
  let Y := pe (yP eA) n
  let t := pe (budP (A.1 :: A.2).length pf.length eA eG cp) n
  have hT : t = pe idP Y + pe cp Y + pe (bndPP (A.1 :: A.2).length eA) Y + refB Y Y +
      pe (bndPP pf.length eG) Y + pe eqP1 Y := by
    show pe (comp (sP _ _ eA eG cp) (yP eA)) n = _
    rw [pe_comp]
    rfl
  have ⟨q1, q2, q3, q4, q5, q6⟩ := sum6 (pe idP Y) (pe cp Y) (pe (bndPP (A.1 :: A.2).length eA) Y) (refB Y Y)
    (pe (bndPP pf.length eG) Y) (pe eqP1 Y)
  -- lengths
  have la : a'.length <= pe eA n + 1 := Found.Owf143.tk_len _ _
  have lz : z.length <= 2 * (n + 1) + 2 + (pe eA n + 1) := by
    show (enc u a').length <= _
    rw [Found.Owf140.enc_len, hu]
    refine Nat.le_trans (Nat.add_le_add_left la _) (Nat.le_of_eq ?_)
    generalize pe eA n + 1 = P
    lib_nat
  have zY : z.length <= Y := Nat.le_trans lz (Nat.le_add_left _ _)
  have nY : n + 1 <= Y := by
    refine Nat.le_trans ?_ zY
    show n + 1 <= (enc u a').length
    rw [Found.Owf140.enc_len, hu]
    exact Nat.le_trans (Nat.le_add_right _ (n + 1)) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
  have uY : u.length <= Y := by rw [hu]; exact nY
  have n1Y : n <= Y := Nat.le_trans (Nat.le_succ n) nY
  -- the identity stage
  have b1 : (3 * z.length + 1) + (3 * z.length + 1) <= t := by
    rw [hT]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 zY) 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 zY) 1)) q1
  have b2 : pe cp z.length <= t := by
    rw [hT]
    exact Nat.le_trans (pe_mono _ _ zY cp) q2
  have b3 : bndP (A.1 :: A.2).length eA n z.length u.length <= t := by
    rw [hT]
    exact Nat.le_trans (Nat.le_trans (bndP_mono _ eA n z.length u.length Y n1Y zY uY)
      (Nat.le_of_eq (bndPP_pe _ eA Y).symm)) q3
  have hrun : RMN.run A (pe eA n) (encN a u) = frun (A.1 :: A.2) (pe eA n) z := by
    show RMN.run A (pe eA n) (enc u a) = RMN.run A (pe eA n) (enc u a')
    exact (Found.Owf155.run_local A (pe eA n) _ _
      (Found.Owf232.tk_tail u a (pe eA n + 1) (pe eA n + 1) (Nat.le_refl _))).symm
  rw [hrun]
  show Found.Owf3.bitOut (pick (resRM Found.Owf228.IdS t z)
    (frun (Fp ++ [CompP (A.1 :: A.2) eA, Ref, CompP pf eG, EqS]) t) none) = _
  rw [Found.Owf228.id_res z t b1]
  show Found.Owf3.bitOut (frun (Fp ++ [CompP (A.1 :: A.2) eA, Ref, CompP pf eG, EqS]) t z) = _
  have hf : frun Fp t z = some (frontF z) :=
    Found.Owf139.frun_le Fp _ _ z _ (hFp z (frontF z) (And.intro (Exists.intro u (Exists.intro a' rfl)) rfl)) b2
  rw [Found.Owf287.frun_app_some _ t Fp z (frontF z) hf, front_val n u a' hu]
  show Found.Owf3.bitOut (pick (resRM (CompP (A.1 :: A.2) eA) t (enc (tr n) (enc z u)))
    (frun [Ref, CompP pf eG, EqS] t) none) = _
  rw [compP_eq (A.1 :: A.2) eA n z u t b3]
  cases hy : frun (A.1 :: A.2) (pe eA n) z with
  | none => rfl
  | some y =>
    have yl : y.length <= Y := by
      have h := Found.Owf125.frun_len _ _ z y hy
      exact Nat.le_trans h (Nat.add_le_add_left lz _)
    have b4 : refB y.length u.length <= t := by
      rw [hT]
      exact Nat.le_trans (refB_mono y.length u.length Y yl uY) q4
    have b5 : bndP pf.length eG y.length y.length u.length <= t := by
      rw [hT]
      exact Nat.le_trans (Nat.le_trans (bndP_mono _ eG y.length y.length u.length Y yl yl uY)
        (Nat.le_of_eq (bndPP_pe _ eG Y).symm)) q5
    have b6 : eqB (G y).length u.length <= t := by
      rw [hT, hst y]
      exact Nat.le_trans (eqB_mono (y.length + 1) u.length (Y + 1) Y (Nat.add_le_add_right yl 1) uY) q6
    show Found.Owf3.bitOut (pick (resRM Ref t (enc y u)) (frun [CompP pf eG, EqS] t) none) = beqL (G y) u
    rw [ref_res y u t b4]
    show Found.Owf3.bitOut (pick (resRM (CompP pf eG) t (enc (tr y.length) (enc y u))) (frun [EqS] t) none) =
      beqL (G y) u
    rw [compP_eq pf eG y.length y u t b5, hpf y]
    show Found.Owf3.bitOut (pick (resRM EqS t (enc (G y) u)) (frun [] t) none) = beqL (G y) u
    rw [eqs_res (G y) u t b6]
    rfl

theorem dist_law_rmn (G : List Bool -> List Bool) (hG : Comp G) (hst : forall s, (G s).length = s.length + 1) :
    DistLawA RMN encN G := by
  intro A eA
  have ⟨pf, eG, hpf⟩ := hG
  have ⟨Fp, cp, hFp⟩ := cf_front
  refine Exists.intro (Found.Owf228.IdS, Fp ++ [CompP (A.1 :: A.2) eA, Ref, CompP pf eG, EqS])
    (Exists.intro (budP (A.1 :: A.2).length pf.length eA eG cp)
    (Exists.intro (fun n a => tk (pe eA n + 1) a) (fun n a u hu => ?_)))
  have e := dist_eq G pf eG hpf hst A eA Fp cp hFp n a u hu
  refine And.intro (fun h => e.trans h) (fun h => ?_)
  have h' := e.symm.trans h
  cases hr : RMN.run A (pe eA n) (encN a u) with
  | none =>
    rw [hr] at h'
    exact Bool.noConfusion h'
  | some y =>
    rw [hr] at h'
    exact Exists.intro y (Found.Owf2.beqL_eq (G y) u h')

end Found.Owf289

#print axioms Found.Owf289.cf_front
#print axioms Found.Owf289.front_val
#print axioms Found.Owf289.sum6
#print axioms Found.Owf289.dist_eq
#print axioms Found.Owf289.dist_law_rmn
