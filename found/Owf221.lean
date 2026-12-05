/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 221. found/Owf221 -- the block map Gt as an iteration (T332L, the general
  generator, P5b 7).

  A family G n of maps is applied to consecutive blocks of n + n bits: Gt (G n) (n + n) t w
  (Owf94).  The state st n acc rest = <1^n, <acc, rest>> (pairs p(a, b) = enc a (enc b [])) is
  stepped by gB G, which appends G n (tk (n + n) rest) to acc and drops n + n bits of rest.
    * IsE3, cf_snd, cf_third: helpers;
    * gB, gB_st: one step on a state; cf_gB: gB G is computed on the states once G n is
      computed on the inputs <1^n, u>;
    * dpI, iter_gB: t steps give acc ++ Gt (G n) (n + n) t w.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf220

namespace Found.Owf221

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf94 (Gt)
open Found.Owf125 (app_nil')
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (unE fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst cf_drop IsE2 cf_app
  IsSp cf_split)

theorem cf_snd : CompF IsE2 (fun z => fE (sE z)) :=
  cf_comp IsE2 IsE sE fE (cf_mono IsE IsE2 sE cf_drop (fun z h => by
      have ⟨a, b, r, hz⟩ := h
      exact Exists.intro a (Exists.intro (enc b r) hz))) cf_fst
    (fun z h => by
      have ⟨a, b, r, hz⟩ := h
      exact Exists.intro b (Exists.intro r (by rw [hz, sE_enc])))

def IsE3 (z : List Bool) : Prop :=
  Exists fun a => Exists fun b => Exists fun c => Exists fun r => z = enc a (enc b (enc c r))

theorem cf_third : CompF IsE3 (fun z => fE (sE (sE z))) :=
  cf_comp IsE3 IsE2 sE (fun z => fE (sE z)) (cf_mono IsE IsE3 sE cf_drop (fun z h => by
      have ⟨a, b, c, r, hz⟩ := h
      exact Exists.intro a (Exists.intro (enc b (enc c r)) hz))) cf_snd
    (fun z h => by
      have ⟨a, b, c, r, hz⟩ := h
      exact Exists.intro b (Exists.intro c (Exists.intro r (by rw [hz, sE_enc]))))

/-- States. -/
def st (n : Nat) (acc rest : List Bool) : List Bool := enc (tr n) (enc (enc acc (enc rest [])) [])

def Pst (z : List Bool) : Prop := Exists fun n => Exists fun acc => Exists fun rest => z = st n acc rest

def appF (w : List Bool) : List Bool := fE w ++ fE (sE w)
def splitF (w : List Bool) : List Bool :=
  enc (tk (fE w).length (fE (sE w))) (enc (fE w) (enc (dp (fE w).length (fE (sE w))) []))
def sndF (w : List Bool) : List Bool := fE (sE w)

def kX (z : List Bool) : List Bool := sndF z
def kAcc (z : List Bool) : List Bool := fE (kX z)
def kRest (z : List Bool) : List Bool := sndF (kX z)
def kK (z : List Bool) : List Bool := appF (enc (fE z) (enc (fE z) []))
def kSp (z : List Bool) : List Bool := splitF (enc (kK z) (enc (kRest z) []))
def kTk (z : List Bool) : List Bool := fE (kSp z)
def kDp (z : List Bool) : List Bool := fE (sE (sE (kSp z)))
def kGin (z : List Bool) : List Bool := enc (fE z) (enc (kTk z) [])

/-- One step. -/
def gB (G : Nat -> List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (fE z) (enc (enc (appF (enc (kAcc z) (enc (G (fE (kGin z)).length (sndF (kGin z))) []))) (enc (kDp z) [])) [])

theorem gB_st (G : Nat -> List Bool -> List Bool) (n : Nat) (acc rest : List Bool) :
    gB G (st n acc rest) = st n (acc ++ G n (tk (n + n) rest)) (dp (n + n) rest) := by
  let z := st n acc rest
  have hN : fE z = tr n := fE_enc _ _
  have hX : kX z = enc acc (enc rest []) := by
    show fE (sE (enc (tr n) (enc (enc acc (enc rest [])) []))) = _
    rw [sE_enc, fE_enc]
  have hAcc : kAcc z = acc := by
    show fE (kX z) = acc
    rw [hX, fE_enc]
  have hRest : kRest z = rest := by
    show fE (sE (kX z)) = rest
    rw [hX, sE_enc, fE_enc]
  have hK : kK z = tr (n + n) := by
    show fE (enc (fE z) (enc (fE z) [])) ++ fE (sE (enc (fE z) (enc (fE z) []))) = _
    rw [fE_enc, sE_enc, fE_enc, hN, tr_app]
  have hSp : kSp z = enc (tk (n + n) rest) (enc (tr (n + n)) (enc (dp (n + n) rest) [])) := by
    show splitF (enc (kK z) (enc (kRest z) [])) = _
    rw [hK, hRest]
    show enc (tk (fE (enc (tr (n + n)) (enc rest []))).length (fE (sE (enc (tr (n + n)) (enc rest [])))))
      (enc (fE (enc (tr (n + n)) (enc rest []))) (enc (dp (fE (enc (tr (n + n)) (enc rest []))).length
        (fE (sE (enc (tr (n + n)) (enc rest []))))) [])) = _
    rw [fE_enc, sE_enc, fE_enc, tr_len]
  have hTk : kTk z = tk (n + n) rest := by
    show fE (kSp z) = _
    rw [hSp, fE_enc]
  have hDp : kDp z = dp (n + n) rest := by
    show fE (sE (sE (kSp z))) = _
    rw [hSp, sE_enc, sE_enc, fE_enc]
  have hGin : kGin z = enc (tr n) (enc (tk (n + n) rest) []) := by
    show enc (fE z) (enc (kTk z) []) = _
    rw [hN, hTk]
  show enc (fE z) (enc (enc (appF (enc (kAcc z) (enc (G (fE (kGin z)).length (sndF (kGin z))) []))) (enc (kDp z) [])) []) = _
  rw [hN, hAcc, hDp, hGin]
  show enc (tr n) (enc (enc (fE (enc acc (enc (G (fE (enc (tr n) (enc (tk (n + n) rest) []))).length
    (fE (sE (enc (tr n) (enc (tk (n + n) rest) []))))) [])) ++
    fE (sE (enc acc (enc (G (fE (enc (tr n) (enc (tk (n + n) rest) []))).length
    (fE (sE (enc (tr n) (enc (tk (n + n) rest) []))))) [])))) (enc (dp (n + n) rest) [])) []) = _
  rw [fE_enc, fE_enc, sE_enc, fE_enc, tr_len, sE_enc, fE_enc]
  all_goals rfl

/-- The inputs of the family: <1^n, u>. -/
def IsG (z : List Bool) : Prop := Exists fun n => Exists fun u => z = enc (tr n) (enc u [])

theorem cf_gB (G : Nat -> List Bool -> List Bool) (hG : CompF IsG (fun z => G (fE z).length (sndF z))) :
    CompF Pst (gB G) := by
  have pE : forall z, Pst z -> IsE z := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    exact Exists.intro (tr n) (Exists.intro _ hz)
  have pE2 : forall z, Pst z -> IsE2 z := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    exact Exists.intro (tr n) (Exists.intro _ (Exists.intro [] hz))
  have cN : CompF Pst fE := cf_mono IsE Pst fE cf_fst pE
  have cX : CompF Pst kX := cf_mono IsE2 Pst _ cf_snd pE2
  have pX : forall z, Pst z -> kX z = enc (kAcc z) (enc (kRest z) []) := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    have e : kX z = enc acc (enc rest []) := by
      rw [hz]
      show fE (sE (enc (tr n) (enc (enc acc (enc rest [])) []))) = _
      rw [sE_enc, fE_enc]
    show kX z = enc (fE (kX z)) (enc (fE (sE (kX z))) [])
    rw [e, fE_enc, sE_enc, fE_enc]
  have cAcc : CompF Pst kAcc := cf_comp Pst IsE kX fE cX cf_fst (fun z h => by
    rw [pX z h]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cRest : CompF Pst kRest := cf_comp Pst IsE2 kX sndF cX cf_snd (fun z h => by
    rw [pX z h]
    exact Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cK : CompF Pst kK := cf_comp Pst IsE2 (fun z => enc (fE z) (enc (fE z) [])) appF (cf_pair Pst fE fE cN cN) cf_app
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have pK : forall z, Pst z -> Exists fun m => kK z = tr m := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    refine Exists.intro (n + n) ?_
    have e : fE z = tr n := by
      rw [hz]
      exact fE_enc _ _
    show appF (enc (fE z) (enc (fE z) [])) = _
    rw [e]
    show fE (enc (tr n) (enc (tr n) [])) ++ fE (sE (enc (tr n) (enc (tr n) []))) = _
    rw [fE_enc, sE_enc, fE_enc, tr_app]
  have cSp : CompF Pst kSp := cf_comp Pst IsSp (fun z => enc (kK z) (enc (kRest z) [])) splitF
    (cf_pair Pst kK kRest cK cRest) cf_split (fun z h => by
      have ⟨m, hm⟩ := pK z h
      show Exists fun n => Exists fun w => enc (kK z) (enc (kRest z) []) = enc (tr n) (enc w [])
      rw [hm]
      exact Exists.intro m (Exists.intro _ rfl))
  have pSp : forall z, IsE3 (kSp z) := fun z => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cTk : CompF Pst kTk := cf_comp Pst IsE kSp fE cSp cf_fst (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cDp : CompF Pst kDp := cf_comp Pst IsE3 kSp (fun z => fE (sE (sE z))) cSp cf_third (fun z _ => pSp z)
  have cGin : CompF Pst kGin := cf_pair Pst fE kTk cN cTk
  have pGin : forall z, Pst z -> IsG (kGin z) := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    refine Exists.intro n (Exists.intro (kTk z) ?_)
    have e : fE z = tr n := by
      rw [hz]
      exact fE_enc _ _
    show enc (fE z) (enc (kTk z) []) = _
    rw [e]
  have cG : CompF Pst (fun z => G (fE (kGin z)).length (sndF (kGin z))) :=
    cf_comp Pst IsG kGin (fun w => G (fE w).length (sndF w)) cGin hG pGin
  have cNew : CompF Pst (fun z => appF (enc (kAcc z) (enc (G (fE (kGin z)).length (sndF (kGin z))) []))) :=
    cf_comp Pst IsE2 _ appF (cf_pair Pst kAcc _ cAcc cG) cf_app
      (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_pair Pst fE _ cN (cf_pair Pst _ kDp cNew cDp)

/-- Dropping t blocks. -/
def dpI (K : Nat) : Nat -> List Bool -> List Bool
  | 0, w => w
  | t + 1, w => dpI K t (dp K w)

theorem appA : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (appA a b c)

theorem iter_gB (G : Nat -> List Bool -> List Bool) (n : Nat) :
    forall (t : Nat) (acc w : List Bool),
      iterL (gB G) t (st n acc w) = st n (acc ++ Gt (G n) (n + n) t w) (dpI (n + n) t w)
  | 0, acc, w => by
    show st n acc w = st n (acc ++ []) w
    rw [app_nil']
  | t + 1, acc, w => by
    show iterL (gB G) t (gB G (st n acc w)) = st n (acc ++ (G n (tk (n + n) w) ++ Gt (G n) (n + n) t (dp (n + n) w)))
      (dpI (n + n) t (dp (n + n) w))
    rw [gB_st, iter_gB G n t, appA]

end Found.Owf221

#print axioms Found.Owf221.cf_snd
#print axioms Found.Owf221.cf_third
#print axioms Found.Owf221.gB_st
#print axioms Found.Owf221.cf_gB
#print axioms Found.Owf221.appA
#print axioms Found.Owf221.iter_gB
