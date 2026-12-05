/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 235. found/Owf235 -- the iterated generator of a family, Gk (Gf p) j s, is computed
  (T332L, the general generator, P5c 8).

  For a family Gf with a parameter string p, computed from <p, s> and stretching by one bit, the
  state <acc, s, p> steps to <acc ++ [hd (Gf p s)], tl (Gf p s), p> (gK3, gK3_pr); j steps give
  acc ++ Gk (Gf p) j s (iter_gK3), and cf_iterG computes <p, 1^j, s> to Gk (Gf p) j s (cf_GkF).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf234

namespace Found.Owf235

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf9 (Gk hd tl)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (IsE3 cf_third sndF appF splitF cf_snd appA)
open Found.Owf222 (IsP cf_cons cf_len cf_nil)
open Found.Owf227 (thr consF splitF_val thr_val appF_val consF_val)
open Found.Owf229 (cf_iterG)
open Found.Owf230 (sK cons_of_len sK_len gk_len)

def pr3 (acc s p : List Bool) : List Bool := enc acc (enc s (enc p []))

def PS3 (z : List Bool) : Prop := Exists fun acc => Exists fun s => Exists fun p => z = pr3 acc s p

def IsPS (w : List Bool) : Prop := Exists fun p => Exists fun s => w = enc p (enc s [])

def GfF (Gf : List Bool -> List Bool -> List Bool) (w : List Bool) : List Bool := Gf (fE w) (sndF w)

def kOne (z : List Bool) : List Bool := tr (pe (.c 1) (tr z.length).length)
def kG3 (Gf : List Bool -> List Bool -> List Bool) (z : List Bool) : List Bool := GfF Gf (enc (thr z) (enc (sndF z) []))
def kSp3 (Gf : List Bool -> List Bool -> List Bool) (z : List Bool) : List Bool := splitF (enc (kOne z) (enc (kG3 Gf z) []))
def kAcc3 (Gf : List Bool -> List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (fE z) (enc (fE (kSp3 Gf z)) []))
def kRest3 (Gf : List Bool -> List Bool -> List Bool) (z : List Bool) : List Bool := enc (thr (kSp3 Gf z)) (enc (thr z) [])
def gK3 (Gf : List Bool -> List Bool -> List Bool) (z : List Bool) : List Bool :=
  consF (enc (kAcc3 Gf z) (enc (kRest3 Gf z) []))

theorem pr3_thr (acc s p : List Bool) : thr (pr3 acc s p) = p := thr_val _ _ _ _

theorem pr3_snd (acc s p : List Bool) : sndF (pr3 acc s p) = s := by
  show fE (sE (enc acc (enc s (enc p [])))) = s
  rw [sE_enc, fE_enc]

theorem cf_gK3 (Gf : List Bool -> List Bool -> List Bool) (hG : CompF IsPS (GfF Gf)) : CompF PS3 (gK3 Gf) := by
  have pE : forall z, PS3 z -> IsE z := fun z h => by
    have ⟨acc, s, p, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, PS3 z -> IsE2 z := fun z h => by
    have ⟨acc, s, p, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have pE3 : forall z, PS3 z -> IsE3 z := fun z h => by
    have ⟨acc, s, p, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))
  have cA : CompF PS3 fE := cf_mono IsE PS3 fE cf_fst pE
  have cS : CompF PS3 sndF := cf_mono IsE2 PS3 _ cf_snd pE2
  have cI : CompF PS3 thr := cf_mono IsE3 PS3 _ cf_third pE3
  have cG : CompF PS3 (kG3 Gf) := cf_comp PS3 IsPS (fun z => enc (thr z) (enc (sndF z) [])) (GfF Gf)
    (cf_pair PS3 thr sndF cI cS) hG (fun z h => by
      have ⟨acc, s, p, hz⟩ := h
      rw [hz, pr3_thr, pr3_snd]
      exact Exists.intro _ (Exists.intro _ rfl))
  have cOne : CompF PS3 kOne := cf_comp PS3 IsU (fun z => tr z.length) _ (cf_len PS3) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  have cSp : CompF PS3 (kSp3 Gf) := cf_comp PS3 IsSp (fun z => enc (kOne z) (enc (kG3 Gf z) [])) splitF
    (cf_pair PS3 kOne (kG3 Gf) cOne cG) cf_split (fun z _ => Exists.intro 1 (Exists.intro _ rfl))
  have cF : CompF PS3 (fun z => fE (kSp3 Gf z)) := cf_comp PS3 IsE (kSp3 Gf) fE cSp cf_fst
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cT : CompF PS3 (fun z => thr (kSp3 Gf z)) := cf_comp PS3 IsE3 (kSp3 Gf) _ cSp cf_third
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cAcc : CompF PS3 (kAcc3 Gf) :=
    cf_comp PS3 IsE2 _ appF (cf_pair PS3 fE _ cA cF) cf_app (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cRest : CompF PS3 (kRest3 Gf) := cf_pair PS3 _ thr cT cI
  exact cf_comp PS3 IsP _ consF (cf_pair PS3 (kAcc3 Gf) (kRest3 Gf) cAcc cRest) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))

theorem gK3_pr (Gf : List Bool -> List Bool -> List Bool) (acc s p : List Bool) (b : Bool) (w : List Bool)
    (hG : Gf p s = b :: w) : gK3 Gf (pr3 acc s p) = pr3 (acc ++ [b]) w p := by
  have hK : kG3 Gf (pr3 acc s p) = b :: w := by
    show Gf (fE (enc (thr (pr3 acc s p)) (enc (sndF (pr3 acc s p)) [])))
      (fE (sE (enc (thr (pr3 acc s p)) (enc (sndF (pr3 acc s p)) [])))) = _
    rw [fE_enc, sE_enc, fE_enc, pr3_thr, pr3_snd, hG]
  have hSp : kSp3 Gf (pr3 acc s p) = enc (tk 1 (b :: w)) (enc (tr 1) (enc (dp 1 (b :: w)) [])) := by
    show splitF (enc (tr 1) (enc (kG3 Gf (pr3 acc s p)) [])) = _
    rw [hK, splitF_val]
  have hAcc : kAcc3 Gf (pr3 acc s p) = acc ++ [b] := by
    have hA : fE (pr3 acc s p) = acc := fE_enc _ _
    show appF (enc (fE (pr3 acc s p)) (enc (fE (kSp3 Gf (pr3 acc s p))) [])) = _
    rw [hA, hSp, fE_enc, appF_val]
    show acc ++ tk 1 (b :: w) = acc ++ [b]
    cases w <;> rfl
  have hRest : kRest3 Gf (pr3 acc s p) = enc w (enc p []) := by
    show enc (thr (kSp3 Gf (pr3 acc s p))) (enc (thr (pr3 acc s p)) []) = _
    rw [hSp, thr_val, pr3_thr]
    cases w <;> rfl
  show consF (enc (kAcc3 Gf (pr3 acc s p)) (enc (kRest3 Gf (pr3 acc s p)) [])) = _
  rw [hAcc, hRest, consF_val]
  all_goals rfl

theorem iter_gK3 (Gf : List Bool -> List Bool -> List Bool) (p : List Bool) (hG1 : forall s : List Bool, (Gf p s).length = s.length + 1) :
    forall (k : Nat) (acc s : List Bool), iterL (gK3 Gf) k (pr3 acc s p) = pr3 (acc ++ Gk (Gf p) k s) (sK (Gf p) k s) p
  | 0, acc, s => by
    show pr3 acc s p = pr3 (acc ++ []) s p
    rw [Found.Owf125.app_nil']
  | k + 1, acc, s => by
    show iterL (gK3 Gf) k (gK3 Gf (pr3 acc s p)) =
      pr3 (acc ++ (hd (Gf p s) :: Gk (Gf p) k (tl (Gf p s)))) (sK (Gf p) k (tl (Gf p s))) p
    rw [gK3_pr Gf acc s p (hd (Gf p s)) (tl (Gf p s)) (cons_of_len (Gf p s) s.length (hG1 s)), iter_gK3 Gf p hG1 k, appA]
    all_goals rfl

def IsJ3 (z : List Bool) : Prop :=
  Exists fun p => Exists fun j => Exists fun s => z = enc p (enc (tr j) (enc s []))

def kX03 (z : List Bool) : List Bool := consF (enc ((fun _ => ([] : List Bool)) z) (enc (enc (thr z) (enc (fE z) [])) []))

theorem pr3_len (acc s p : List Bool) : (pr3 acc s p).length = 2 * acc.length + 2 * s.length + 2 * p.length + 6 := by
  show (enc acc (enc s (enc p []))).length = _
  rw [enc_len, enc_len, enc_len]
  show acc.length + acc.length + 2 + (s.length + s.length + 2 + (p.length + p.length + 2 + 0)) = _
  generalize acc.length = a
  generalize s.length = b
  generalize p.length = c
  lib_nat

theorem cf_GkF (Gf : List Bool -> List Bool -> List Bool) (hG : CompF IsPS (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) :
    CompF IsJ3 (fun z => Gk (Gf (fE z)) (sndF z).length (thr z)) := by
  have pE : forall z, IsJ3 z -> IsE z := fun z h => by
    have ⟨p, j, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz)
  have pE2 : forall z, IsJ3 z -> IsE2 z := fun z h => by
    have ⟨p, j, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ hz))
  have pE3 : forall z, IsJ3 z -> IsE3 z := fun z h => by
    have ⟨p, j, s, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] hz)))
  have vals : forall z, IsJ3 z -> Exists fun p => Exists fun j => Exists fun s =>
      fE z = p /\ sndF z = tr j /\ thr z = s /\ z.length = p.length + p.length + 2 + (j + j + 2 + (s.length + s.length + 2 + 0)) := by
    intro z h
    have ⟨p, j, s, hz⟩ := h
    refine Exists.intro p (Exists.intro j (Exists.intro s (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [hz, fE_enc]
    · rw [hz]
      show fE (sE (enc p (enc (tr j) (enc s [])))) = _
      rw [sE_enc, fE_enc]
    · rw [hz, thr_val]
    · rw [hz, enc_len, enc_len, enc_len, tr_len]
      all_goals rfl
  have cX0 : CompF IsJ3 kX03 := cf_comp IsJ3 IsP _ consF
    (cf_pair IsJ3 _ _ (cf_nil IsJ3) (cf_pair IsJ3 thr fE (cf_mono IsE3 IsJ3 _ cf_third pE3) (cf_mono IsE IsJ3 fE cf_fst pE)))
    cf_cons (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have vX0 : forall z, kX03 z = pr3 [] (thr z) (fE z) := by
    intro z
    show consF (enc [] (enc (enc (thr z) (enc (fE z) [])) [])) = _
    rw [consF_val]
    all_goals rfl
  have cIt := cf_iterG IsJ3 PS3 (gK3 Gf) kX03 sndF (fun z => (sndF z).length) (cf_gK3 Gf hG) cX0
    (cf_mono IsE2 IsJ3 _ cf_snd pE2)
    (fun z h => by
      have ⟨p, j, s, e1, e2, e3, e4⟩ := vals z h
      show sndF z = tr (sndF z).length
      rw [e2, tr_len])
    (.add (.mul (.c 4) .x) (.c 4))
    (fun z h k hk => by
      have ⟨p, j, s, e1, e2, e3, e4⟩ := vals z h
      rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _) k [] (thr z)]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))) ?_
      rw [pr3_len, sK_len (Gf (fE z)) (hG1 _), e3, e1, e4]
      have hk' : k <= j := by
        rw [e2, tr_len] at hk
        exact Nat.le_of_lt hk
      show 2 * ([] ++ Gk (Gf p) k s).length + 2 * s.length + 2 * p.length + 6 <= _
      rw [show ([] ++ Gk (Gf p) k s) = Gk (Gf p) k s from rfl, gk_len]
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk') _) _) 6) ?_
      show 2 * j + 2 * s.length + 2 * p.length + 6 <=
        4 * (p.length + p.length + 2 + (j + j + 2 + (s.length + s.length + 2 + 0))) + 4
      exact Nat.le.intro (k := 6 * p.length + 6 * j + 6 * s.length + 22) (by
        generalize s.length = q
        generalize p.length = c
        lib_nat))
  have cOut := cf_comp IsJ3 PS3 _ fE cIt (cf_mono IsE PS3 fE cf_fst (fun z h => by
      have ⟨a, s, p, hz⟩ := h
      exact Exists.intro _ (Exists.intro _ hz)))
    (fun z h => by
      show PS3 (iterL (gK3 Gf) (sndF z).length (kX03 z))
      rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _)]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  refine cf_ext IsJ3 _ _ cOut (fun z h => ?_)
  show Gk (Gf (fE z)) (sndF z).length (thr z) = fE (iterL (gK3 Gf) (sndF z).length (kX03 z))
  rw [vX0 z, iter_gK3 Gf (fE z) (hG1 _)]
  show _ = fE (enc ([] ++ Gk (Gf (fE z)) (sndF z).length (thr z)) (enc _ (enc _ [])))
  rw [fE_enc]
  all_goals rfl

end Found.Owf235

#print axioms Found.Owf235.pr3_thr
#print axioms Found.Owf235.pr3_snd
#print axioms Found.Owf235.cf_gK3
#print axioms Found.Owf235.gK3_pr
#print axioms Found.Owf235.iter_gK3
#print axioms Found.Owf235.pr3_len
#print axioms Found.Owf235.cf_GkF
