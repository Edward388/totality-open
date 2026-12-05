/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 219. found/Owf219 -- maps computed on a set of inputs, and their closure rules
  (T332L, the general generator, P5b 5).

  unE reads enc x w back as (x, w).  CompF P h says that a stage list computes h on every input
  with the property P (CompR of "P z and y = h z").  Such maps compose (cf_comp), pair up
  (cf_pair), restrict (cf_mono) and may be replaced by maps that agree on P (cf_ext); the first
  component, the rest, the append of two components and the unary split are CompF on the inputs
  of the right shape (cf_fst, cf_drop, cf_app, cf_split).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf218

namespace Found.Owf219

open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf187 (CompR compR_comp compR_drop)
open Found.Owf188 (compR_mono)
open Found.Owf217 (compR_fst compR_app)
open Found.Owf218 (pair_comp)

/-- Reading enc x w back. -/
def unE : List Bool -> List Bool × List Bool
  | [] => ([], [])
  | _ :: [] => ([], [])
  | true :: _ :: r => ([], r)
  | false :: c :: r => (c :: (unE r).1, (unE r).2)

def fE (z : List Bool) : List Bool := (unE z).1
def sE (z : List Bool) : List Bool := (unE z).2

theorem unE_enc : forall (x w : List Bool), unE (enc x w) = (x, w)
  | [], _ => rfl
  | b :: x, w => by
    show (b :: (unE (enc x w)).1, (unE (enc x w)).2) = (b :: x, w)
    rw [unE_enc x w]

theorem fE_enc (x w : List Bool) : fE (enc x w) = x := congrArg Prod.fst (unE_enc x w)
theorem sE_enc (x w : List Bool) : sE (enc x w) = w := congrArg Prod.snd (unE_enc x w)

/-- h is computed on the inputs with P. -/
def CompF (P : List Bool -> Prop) (h : List Bool -> List Bool) : Prop :=
  CompR (fun z y => P z /\ y = h z)

theorem cf_comp (P Q : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF Q h2)
    (hPQ : forall z, P z -> Q (h1 z)) : CompF P (fun z => h2 (h1 z)) :=
  compR_mono _ _ (compR_comp _ _ c1 c2) (fun z _ hzy =>
    Exists.intro (h1 z) (And.intro (And.intro hzy.1 rfl) (And.intro (hPQ z hzy.1) hzy.2)))

theorem cf_pair (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2) :
    CompF P (fun z => enc (h1 z) (enc (h2 z) [])) :=
  compR_mono _ _ (pair_comp _ _ c1 c2) (fun z _ hzy =>
    Exists.intro (h1 z) (Exists.intro (h2 z) (And.intro (And.intro hzy.1 rfl) (And.intro (And.intro hzy.1 rfl) hzy.2))))

theorem cf_mono (P P' : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) (hP : forall z, P' z -> P z) :
    CompF P' h :=
  compR_mono _ _ c (fun z _ hzy => And.intro (hP z hzy.1) hzy.2)

theorem cf_ext (P : List Bool -> Prop) (h h' : List Bool -> List Bool) (c : CompF P h)
    (he : forall z, P z -> h' z = h z) : CompF P h' :=
  compR_mono _ _ c (fun z _ hzy => And.intro hzy.1 (hzy.2.trans (he z hzy.1)))

def IsE (z : List Bool) : Prop := Exists fun a => Exists fun r => z = enc a r

theorem cf_fst : CompF IsE fE :=
  compR_mono _ _ compR_fst (fun z y hzy => by
    have ⟨⟨a, r, hz⟩, hy⟩ := hzy
    refine Exists.intro r ?_
    rw [hy, hz, fE_enc])

theorem cf_drop : CompF IsE sE :=
  compR_mono _ _ compR_drop (fun z y hzy => by
    have ⟨⟨a, r, hz⟩, hy⟩ := hzy
    refine Exists.intro a ?_
    rw [hy, hz, sE_enc])

def IsE2 (z : List Bool) : Prop := Exists fun a => Exists fun b => Exists fun r => z = enc a (enc b r)

theorem cf_app : CompF IsE2 (fun z => fE z ++ fE (sE z)) :=
  compR_mono _ _ compR_app (fun z y hzy => by
    have ⟨⟨a, b, r, hz⟩, hy0⟩ := hzy
    have hy : y = fE z ++ fE (sE z) := hy0
    refine Exists.intro a (Exists.intro b (Exists.intro r (And.intro hz ?_)))
    rw [hy, hz, fE_enc, sE_enc, fE_enc])

def IsSp (z : List Bool) : Prop := Exists fun n => Exists fun w => z = enc (tr n) (enc w [])

theorem cf_split : CompF IsSp (fun z => enc (tk (fE z).length (fE (sE z))) (enc (fE z) (enc (dp (fE z).length (fE (sE z))) []))) :=
  compR_mono _ _ Found.Owf192.compR_split (fun z y hzy => by
    have ⟨⟨n, w, hz⟩, hy0⟩ := hzy
    have hy : y = enc (tk (fE z).length (fE (sE z))) (enc (fE z) (enc (dp (fE z).length (fE (sE z))) [])) := hy0
    refine Exists.intro n (Exists.intro w (And.intro hz ?_))
    rw [hy, hz, fE_enc, sE_enc, fE_enc, tr_len])

theorem cf_id (P : List Bool -> Prop) : CompF P (fun z => z) :=
  compR_mono _ _ Found.Owf218.compR_id (fun _ _ hzy => hzy.2)

end Found.Owf219

#print axioms Found.Owf219.unE_enc
#print axioms Found.Owf219.fE_enc
#print axioms Found.Owf219.sE_enc
#print axioms Found.Owf219.cf_comp
#print axioms Found.Owf219.cf_pair
#print axioms Found.Owf219.cf_mono
#print axioms Found.Owf219.cf_ext
#print axioms Found.Owf219.cf_fst
#print axioms Found.Owf219.cf_drop
#print axioms Found.Owf219.cf_app
#print axioms Found.Owf219.cf_split
#print axioms Found.Owf219.cf_id
