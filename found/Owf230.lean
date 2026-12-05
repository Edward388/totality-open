/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 230. found/Owf230 -- the iterated generator Gk G j s is computed (T332L, the
  general generator, P5c 3).

  For a computable G that stretches by one bit, the state <acc, s> steps to
  <acc ++ [hd (G s)], tl (G s)> (gK: split G s at 1); j steps give acc ++ Gk G j s (iter_gK),
  and cf_iterG (Owf229) computes <1^j, s> to Gk G j s (cf_Gk).
    * pr, PS, gK, gK_pr, cf_gK, sK, iter_gK, sK_len, cf_Gk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf229

namespace Found.Owf230

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf9 (Gk hd tl)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf188 (enc_le_l enc_le_r)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (IsE3 cf_third sndF appF splitF cf_snd appA)
open Found.Owf222 (cf_len cf_nil)
open Found.Owf225 (comp_cf)
open Found.Owf227 (thr splitF_val thr_val appF_val)
open Found.Owf229 (cf_iterG)

def pr (acc s : List Bool) : List Bool := enc acc (enc s [])

def PS (z : List Bool) : Prop := Exists fun acc => Exists fun s => z = pr acc s

def kOne (z : List Bool) : List Bool := tr (pe (.c 1) (tr z.length).length)
def kG (G : List Bool -> List Bool) (z : List Bool) : List Bool := G (sndF z)
def kSp (G : List Bool -> List Bool) (z : List Bool) : List Bool := splitF (enc (kOne z) (enc (kG G z) []))
def gK (G : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (appF (enc (fE z) (enc (fE (kSp G z)) []))) (enc (thr (kSp G z)) [])

theorem cf_gK (G : List Bool -> List Bool) (hG : Comp G) : CompF PS (gK G) := by
  have pE : forall z, PS z -> IsE z := fun z h => by
    have ⟨acc, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, PS z -> IsE2 z := fun z h => by
    have ⟨acc, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro [] hz))
  have cA : CompF PS fE := cf_mono IsE PS fE cf_fst pE
  have cS : CompF PS sndF := cf_mono IsE2 PS _ cf_snd pE2
  have cG : CompF PS (kG G) := cf_comp PS (fun _ => True) sndF G cS (comp_cf _ G hG) (fun _ _ => True.intro)
  have cOne : CompF PS kOne := cf_comp PS IsU (fun z => tr z.length) _ (cf_len PS) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  have cSp : CompF PS (kSp G) := cf_comp PS IsSp (fun z => enc (kOne z) (enc (kG G z) [])) splitF
    (cf_pair PS kOne (kG G) cOne cG) cf_split (fun z _ => Exists.intro 1 (Exists.intro _ rfl))
  have cF : CompF PS (fun z => fE (kSp G z)) := cf_comp PS IsE (kSp G) fE cSp cf_fst
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cT : CompF PS (fun z => thr (kSp G z)) := cf_comp PS IsE3 (kSp G) _ cSp cf_third
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cAcc : CompF PS (fun z => appF (enc (fE z) (enc (fE (kSp G z)) []))) :=
    cf_comp PS IsE2 _ appF (cf_pair PS fE _ cA cF) cf_app (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_pair PS _ _ cAcc cT

theorem gK_pr (G : List Bool -> List Bool) (acc s : List Bool) (b : Bool) (w : List Bool) (hG : G s = b :: w) :
    gK G (pr acc s) = pr (acc ++ [b]) w := by
  have hA : fE (pr acc s) = acc := fE_enc _ _
  have hS : sndF (pr acc s) = s := by
    show fE (sE (enc acc (enc s []))) = s
    rw [sE_enc, fE_enc]
  have hSp : kSp G (pr acc s) = enc (tk 1 (b :: w)) (enc (tr 1) (enc (dp 1 (b :: w)) [])) := by
    show splitF (enc (tr 1) (enc (G (sndF (pr acc s))) [])) = _
    rw [hS, hG, splitF_val]
  show enc (appF (enc (fE (pr acc s)) (enc (fE (kSp G (pr acc s))) []))) (enc (thr (kSp G (pr acc s))) []) = _
  rw [hA, hSp, fE_enc, thr_val, appF_val]
  cases w <;> rfl

def sK (G : List Bool -> List Bool) : Nat -> List Bool -> List Bool
  | 0, s => s
  | k + 1, s => sK G k (tl (G s))

theorem cons_of_len (u : List Bool) (n : Nat) (h : u.length = n + 1) : u = hd u :: tl u := by
  cases u with
  | nil => exact Nat.noConfusion h
  | cons b w => rfl

theorem iter_gK (G : List Bool -> List Bool) (hG1 : forall s : List Bool, (G s).length = s.length + 1) :
    forall (k : Nat) (acc s : List Bool), iterL (gK G) k (pr acc s) = pr (acc ++ Gk G k s) (sK G k s)
  | 0, acc, s => by
    show pr acc s = pr (acc ++ []) s
    rw [Found.Owf125.app_nil']
  | k + 1, acc, s => by
    show iterL (gK G) k (gK G (pr acc s)) = pr (acc ++ (hd (G s) :: Gk G k (tl (G s)))) (sK G k (tl (G s)))
    rw [gK_pr G acc s (hd (G s)) (tl (G s)) (cons_of_len (G s) s.length (hG1 s)), iter_gK G hG1 k, appA]
    all_goals rfl

theorem tl_len (u : List Bool) (n : Nat) (h : u.length = n + 1) : (tl u).length = n := by
  cases u with
  | nil => exact Nat.noConfusion h
  | cons b w => exact Nat.succ.inj h

theorem sK_len (G : List Bool -> List Bool) (hG1 : forall s : List Bool, (G s).length = s.length + 1) :
    forall (k : Nat) (s : List Bool), (sK G k s).length = s.length
  | 0, _ => rfl
  | k + 1, s => (sK_len G hG1 k (tl (G s))).trans (tl_len (G s) s.length (hG1 s))

theorem gk_len (G : List Bool -> List Bool) : forall (k : Nat) (s : List Bool), (Gk G k s).length = k
  | 0, _ => rfl
  | k + 1, s => congrArg Nat.succ (gk_len G k (tl (G s)))

def IsJS (z : List Bool) : Prop := Exists fun j => Exists fun s => z = enc (tr j) (enc s [])

def kX0 (z : List Bool) : List Bool := enc ((fun _ => ([] : List Bool)) z) (enc (sndF z) [])

theorem pr_len (acc s : List Bool) : (pr acc s).length = 2 * acc.length + 2 * s.length + 4 := by
  show (enc acc (enc s [])).length = _
  rw [enc_len, enc_len]
  show acc.length + acc.length + 2 + (s.length + s.length + 2 + 0) = _
  generalize acc.length = a
  generalize s.length = b
  lib_nat

theorem cf_Gk (G : List Bool -> List Bool) (hG : Comp G) (hG1 : forall s : List Bool, (G s).length = s.length + 1) :
    CompF IsJS (fun z => Gk G (fE z).length (sndF z)) := by
  have pE : forall z, IsJS z -> IsE z := fun z h => by
    have ⟨j, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, IsJS z -> IsE2 z := fun z h => by
    have ⟨j, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro [] hz))
  have cX0 : CompF IsJS kX0 := cf_pair IsJS _ sndF (cf_nil IsJS) (cf_mono IsE2 IsJS _ cf_snd pE2)
  have vX0 : forall z, IsJS z -> kX0 z = pr [] (sndF z) := fun z _ => rfl
  have cIt := cf_iterG IsJS PS (gK G) kX0 fE (fun z => (fE z).length) (cf_gK G hG) cX0 (cf_mono IsE IsJS fE cf_fst pE)
    (fun z h => by
      have ⟨j, s, hz⟩ := h
      show fE z = tr (fE z).length
      rw [hz, fE_enc, tr_len])
    (.add (.mul (.c 4) .x) (.c 4))
    (fun z h i hi => by
      have ⟨j, s, hz⟩ := h
      have hj : (fE z).length = j := by rw [hz, fE_enc, tr_len]
      have hs : sndF z = s := by
        rw [hz]
        show fE (sE (enc (tr j) (enc s []))) = s
        rw [sE_enc, fE_enc]
      have hL : z.length = j + j + 2 + (s.length + s.length + 2 + 0) := by
        rw [hz, enc_len, enc_len, tr_len]
        all_goals rfl
      rw [vX0 z h, iter_gK G hG1 i [] (sndF z), hs]
      refine And.intro (Exists.intro _ (Exists.intro _ rfl)) ?_
      rw [pr_len, sK_len G hG1]
      show 2 * (Gk G i s).length + 2 * s.length + 4 <= 4 * z.length + 4
      rw [gk_len, hL]
      have hi' : i <= j := by
        rw [<- hj]
        exact Nat.le_of_lt hi
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hi') _) 4) ?_
      exact Nat.le.intro (k := 6 * j + 6 * s.length + 16) (by
        generalize s.length = q
        lib_nat))
  have cOut := cf_comp IsJS PS _ fE cIt (cf_mono IsE PS fE cf_fst (fun z h => by
      have ⟨a, s, hz⟩ := h
      exact Exists.intro _ (Exists.intro _ hz)))
    (fun z h => by
      show PS (iterL (gK G) (fE z).length (kX0 z))
      rw [vX0 z h, iter_gK G hG1]
      exact Exists.intro _ (Exists.intro _ rfl))
  refine cf_ext IsJS _ _ cOut (fun z h => ?_)
  show Gk G (fE z).length (sndF z) = fE (iterL (gK G) (fE z).length (kX0 z))
  rw [vX0 z h, iter_gK G hG1]
  show _ = fE (enc ([] ++ Gk G (fE z).length (sndF z)) (enc _ []))
  rw [fE_enc]
  all_goals rfl

end Found.Owf230

#print axioms Found.Owf230.cf_gK
#print axioms Found.Owf230.gK_pr
#print axioms Found.Owf230.cons_of_len
#print axioms Found.Owf230.iter_gK
#print axioms Found.Owf230.tl_len
#print axioms Found.Owf230.sK_len
#print axioms Found.Owf230.gk_len
#print axioms Found.Owf230.pr_len
#print axioms Found.Owf230.cf_Gk
