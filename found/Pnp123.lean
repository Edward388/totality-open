/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 123. found/Pnp123 -- the variables of the approximation, and the circuit restricted
  to off-diagonal edge variables (proof complexity ladder, step 2).

  The sets produced by the transversal tree use only variables of the starting set and of the
  list; the cut sets add a new variable at each step, so their variables are pairwise
  different. Hence, if every input gate of a circuit reads a variable with property P, every
  clause, monomial and correction set of its approximation uses only such variables, and every
  correction set has pairwise different variables. The restriction of a circuit replaces every
  input gate whose variable is not an off-diagonal edge variable p(i, j) (i <> j, i, j < n) by
  the constant 0; it computes the original circuit on the input masked to those variables.
  Proved:
    * tr_vars, tr_snd_distinct: variables and distinctness in the tree;
    * apx_vars, allKL_distinct, allKR_distinct: for a whole circuit;
    * restrict_eval, restrict_inp: the restricted circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp122

namespace Found.Pnp123

open Found.Pnp65 (bv anyI)
open Found.Pnp115 (Pw anyL mem_cons_cases beq_self)
open Found.Pnp116 (memN pierce firstU tr tr_none tr_some mem_brs1 mem_brs2 firstU_some mem_app memN_mem)
open Found.Pnp119 (GD Lf Rf KL KR cm mem_cm joinL mem_joinL fD fC Md Ma Da Ca)
open Found.Pnp120 (Apx selF cstA inpA nthA apx apxG gdOf allKL allKR mapL)
open Found.Pnp121 (mem_selF mem_allKL mem_allKR)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp113 (Gate gval evalR nthV)
open Found.Pnp104 (pv)

/-! Variables in the tree. -/

def VarsOK (P : Nat -> Bool) (F : List (List Nat)) : Prop := forall m, m ∈ F -> forall v, v ∈ m -> P v = true

theorem tr_vars (C : List (List Nat)) : forall (d : Nat) (p m : List Nat), (m ∈ (tr C d p).1 \/ m ∈ (tr C d p).2) ->
    forall v, v ∈ m -> v ∈ p \/ Exists fun q => q ∈ C /\ v ∈ q
  | 0, p, m, h, v, hv => by
    cases h with
    | inl l => exact nomatch l
    | inr r =>
      cases mem_cons_cases r with
      | inl q => rw [q] at hv; exact Or.inl hv
      | inr h2 => exact nomatch h2
  | d + 1, p, m, h, v, hv => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e] at h
      cases h with
      | inl l =>
        cases mem_cons_cases l with
        | inl q => rw [q] at hv; exact Or.inl hv
        | inr h2 => exact nomatch h2
      | inr r => exact nomatch r
    | some q0 =>
      rw [tr_some C d p q0 e] at h
      have hq0 := firstU_some p C q0 e
      have step : forall u, u ∈ q0 -> (m ∈ (tr C d (u :: p)).1 \/ m ∈ (tr C d (u :: p)).2) ->
          v ∈ p \/ Exists fun q => q ∈ C /\ v ∈ q := by
        intro u hu hm
        cases tr_vars C d (u :: p) m hm v hv with
        | inl l =>
          cases mem_cons_cases l with
          | inl q => rw [q]; exact Or.inr (Exists.intro q0 (And.intro hq0.1 hu))
          | inr h2 => exact Or.inl h2
        | inr r => exact Or.inr r
      cases h with
      | inl l =>
        cases mem_brs1 _ m q0 l with
        | intro u hu => exact step u hu.1 (Or.inl hu.2)
      | inr r =>
        cases mem_brs2 _ m q0 r with
        | intro u hu => exact step u hu.1 (Or.inr hu.2)

theorem tr_ok (P : Nat -> Bool) (C : List (List Nat)) (hC : VarsOK P C) (d : Nat) :
    VarsOK P (tr C d []).1 /\ VarsOK P (tr C d []).2 := by
  refine And.intro (fun m hm v hv => ?_) (fun m hm v hv => ?_)
  · cases tr_vars C d [] m (Or.inl hm) v hv with
    | inl l => exact nomatch l
    | inr r => cases r with | intro q hq => exact hC q hq.1 v hq.2
  · cases tr_vars C d [] m (Or.inr hm) v hv with
    | inl l => exact nomatch l
    | inr r => cases r with | intro q hq => exact hC q hq.1 v hq.2

/-! Distinct variables in cut sets. -/

def Dist (m : List Nat) : Prop := Pw (fun a b => Not (a = b)) m

theorem memN_of_mem (v : Nat) : forall l : List Nat, v ∈ l -> memN v l = true
  | [], h => nomatch h
  | a :: l, h => by
    show (Nat.beq v a || memN v l) = true
    cases mem_cons_cases h with
    | inl q => rw [q, beq_self]; rfl
    | inr h2 => rw [memN_of_mem v l h2]; exact Found.Pnp65.or_true_r _

theorem tr_snd_distinct (C : List (List Nat)) : forall (d : Nat) (p m : List Nat), Dist p -> m ∈ (tr C d p).2 -> Dist m
  | 0, p, m, hp, h => by
    cases mem_cons_cases h with
    | inl q => rw [q]; exact hp
    | inr h2 => exact nomatch h2
  | d + 1, p, m, hp, h => by
    cases e : firstU p C with
    | none =>
      rw [tr_none C d p e] at h
      exact nomatch h
    | some q0 =>
      rw [tr_some C d p q0 e] at h
      have hq0 := firstU_some p C q0 e
      cases mem_brs2 _ m q0 h with
      | intro u hu =>
        refine tr_snd_distinct C d (u :: p) m (And.intro (fun w hw ewu => ?_) hp) hu.2
        have t : memN u p = false := anyL_false_all (fun v => memN v p) q0 hq0.2 u hu.1
        rw [memN_of_mem u p (ewu ▸ hw)] at t
        exact Bool.noConfusion t

/-! A whole circuit. -/

def gOK (P : Nat -> Bool) : Gate -> Prop
  | .inp i => P i = true
  | .cst _ => True
  | .op _ _ _ _ => True

def InpOK (P : Nat -> Bool) : List Gate -> Prop
  | [] => True
  | g :: gs => gOK P g /\ InpOK P gs

def AOK (P : Nat -> Bool) (A : Apx) : Prop :=
  (forall b, VarsOK P (A.L b)) /\ (forall b, VarsOK P (A.R b)) /\ VarsOK P A.KL /\ VarsOK P A.KR

theorem ok_selF (P : Nat -> Bool) (b : Bool) (u w : List (List Nat)) (hu : VarsOK P u) (hw : VarsOK P w) :
    VarsOK P (selF b u w) := fun m hm => by
  cases mem_selF b u w m hm with
  | inl l => exact hu m l
  | inr r => exact hw m r

theorem ok_nil (P : Nat -> Bool) : VarsOK P [] := fun _ h => nomatch h
theorem ok_nilnil (P : Nat -> Bool) : VarsOK P [[]] := fun m hm v hv => by
  cases mem_cons_cases hm with
  | inl q => rw [q] at hv; exact nomatch hv
  | inr h2 => exact nomatch h2
theorem ok_one (P : Nat -> Bool) (i : Nat) (hi : P i = true) : VarsOK P [[i]] := fun m hm v hv => by
  cases mem_cons_cases hm with
  | inl q =>
    rw [q] at hv
    cases mem_cons_cases hv with
    | inl q' => rw [q']; exact hi
    | inr h2 => exact nomatch h2
  | inr h2 => exact nomatch h2

theorem cst_ok (P : Nat -> Bool) (v : Nat × Nat) : AOK P (cstA v) :=
  And.intro (fun _ => ok_selF P _ _ _ (ok_nil P) (ok_nilnil P))
    (And.intro (fun _ => ok_selF P _ _ _ (ok_nilnil P) (ok_nil P)) (And.intro (ok_nil P) (ok_nil P)))

theorem inp_ok (P : Nat -> Bool) (i : Nat) (hi : P i = true) : AOK P (inpA i) :=
  And.intro (fun _ => ok_selF P _ _ _ (ok_nil P) (ok_selF P _ _ _ (ok_one P i hi) (ok_nilnil P)))
    (And.intro (fun _ => ok_selF P _ _ _ (ok_nilnil P) (ok_selF P _ _ _ (ok_one P i hi) (ok_nil P)))
      (And.intro (ok_nil P) (ok_nil P)))

theorem ok_join (P : Nat -> Bool) (A B : List (List Nat)) (hA : VarsOK P A) (hB : VarsOK P B) : VarsOK P (joinL A B) :=
  fun m hm v hv => by
    cases mem_joinL A B m hm with
    | intro a ha =>
      cases ha.2 with
      | intro b hb =>
        rw [hb.2] at hv
        cases mem_app v a b hv with
        | inl l => exact hA a ha.1 v l
        | inr r => exact hB b hb.1 v r

theorem ok_cm {α : Type} (P : Nat -> Bool) (f : α -> List (List Nat)) (L : List α) (h : forall u, VarsOK P (f u)) :
    VarsOK P (cm f L) := fun m hm v hv => by
  cases mem_cm f m L hm with
  | intro u hu => exact h u m hu.2 v hv

theorem nthA_ok (P : Nat -> Bool) : forall (As : List Apx), (forall A, A ∈ As -> AOK P A) -> forall j, AOK P (nthA As j)
  | [], _, _ => cst_ok P (0, 0)
  | A :: _, h, 0 => h A (List.Mem.head _)
  | A :: As, h, j + 1 => nthA_ok P As (fun B hB => h B (List.Mem.tail A hB)) j

theorem apx_vars (P : Nat -> Bool) (s r : Nat) (X : List (Nat -> Bool)) : forall C : List Gate, InpOK P C ->
    forall A, A ∈ apx s r X C -> AOK P A
  | [], _, _, h => nomatch h
  | g :: gs, hC, A, h => by
    cases mem_cons_cases h with
    | inr h2 => exact apx_vars P s r X gs hC.2 A h2
    | inl q =>
      rw [q]
      have hch := nthA_ok P (apx s r X gs) (apx_vars P s r X gs hC.2)
      cases g with
      | inp i => exact inp_ok P i hC.1
      | cst v => exact cst_ok P v
      | op f _ j k =>
        have hfD : forall u, VarsOK P (fD (gdOf X gs (apx s r X gs) f j k) u) :=
          fun u => ok_join P _ _ ((hch j).2.1 u.1) ((hch k).2.1 u.2)
        have hfC : forall u, VarsOK P (fC (gdOf X gs (apx s r X gs) f j k) u) :=
          fun u => ok_join P _ _ ((hch j).1 _) ((hch k).1 _)
        exact And.intro (fun a => (tr_ok P _ (ok_cm P _ _ hfD) s).1)
          (And.intro (fun a => (tr_ok P _ (ok_cm P _ _ hfC) r).1)
            (And.intro (tr_ok P _ (ok_cm P _ _ hfD) s).2 (tr_ok P _ (ok_cm P _ _ hfC) r).2))

theorem allKL_vars (P : Nat -> Bool) (s r : Nat) (X : List (Nat -> Bool)) (C : List Gate) (hC : InpOK P C) :
    VarsOK P (allKL (apx s r X C)) := fun T hT v hv => by
  cases mem_allKL T _ hT with
  | intro A hA => exact (apx_vars P s r X C hC A hA.1).2.2.1 T hA.2 v hv

theorem allKR_vars (P : Nat -> Bool) (s r : Nat) (X : List (Nat -> Bool)) (C : List Gate) (hC : InpOK P C) :
    VarsOK P (allKR (apx s r X C)) := fun T hT v hv => by
  cases mem_allKR T _ hT with
  | intro A hA => exact (apx_vars P s r X C hC A hA.1).2.2.2 T hA.2 v hv

theorem out_vars (P : Nat -> Bool) (s r : Nat) (X : List (Nat -> Bool)) (C : List Gate) (hC : InpOK P C) :
    VarsOK P ((nthA (apx s r X C) 0).L (0, 0)) :=
  (nthA_ok P _ (apx_vars P s r X C hC) 0).1 (0, 0)

theorem apx_dist (s r : Nat) (X : List (Nat -> Bool)) : forall (C : List Gate) (A : Apx), A ∈ apx s r X C ->
    (forall T, T ∈ A.KL -> Dist T) /\ (forall T, T ∈ A.KR -> Dist T)
  | [], _, h => nomatch h
  | g :: gs, A, h => by
    cases mem_cons_cases h with
    | inr h2 => exact apx_dist s r X gs A h2
    | inl q =>
      rw [q]
      cases g with
      | inp i => exact And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
      | cst v => exact And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)
      | op f _ j k =>
        exact And.intro (fun T hT => tr_snd_distinct _ s [] T True.intro hT)
          (fun T hT => tr_snd_distinct _ r [] T True.intro hT)

theorem allKL_distinct (s r : Nat) (X : List (Nat -> Bool)) (C : List Gate) (T : List Nat)
    (hT : T ∈ allKL (apx s r X C)) : Dist T := by
  cases mem_allKL T _ hT with
  | intro A hA => exact (apx_dist s r X C A hA.1).1 T hA.2

theorem allKR_distinct (s r : Nat) (X : List (Nat -> Bool)) (C : List Gate) (T : List Nat)
    (hT : T ∈ allKR (apx s r X C)) : Dist T := by
  cases mem_allKR T _ hT with
  | intro A hA => exact (apx_dist s r X C A hA.1).2 T hA.2

/-! The restriction to off-diagonal edge variables. -/

/-- v is p(i, j) with i, j < n and i <> j. -/
def offE (n v : Nat) : Bool := Nat.blt v (n * n) && !(anyI (fun i => Nat.beq v (pv n i i)) n)

def selG (b : Bool) (g h : Gate) : Gate := match b with | true => g | false => h

def restrictG (n : Nat) : Gate -> Gate
  | .inp i => selG (offE n i) (Gate.inp i) (Gate.cst (0, 0))
  | .cst v => Gate.cst v
  | .op f hf j k => Gate.op f hf j k

def restrict (n : Nat) (C : List Gate) : List Gate := mapL (restrictG n) C

def maskX (n : Nat) (x : Nat -> Bool) (v : Nat) : Bool := offE n v && x v

theorem restrict_eval (n : Nat) (x : Nat -> Bool) : forall C : List Gate, evalR x (restrict n C) = evalR (maskX n x) C
  | [] => rfl
  | g :: gs => by
    show gval x (evalR x (restrict n gs)) (restrictG n g) :: evalR x (restrict n gs) =
      gval (maskX n x) (evalR (maskX n x) gs) g :: evalR (maskX n x) gs
    rw [restrict_eval n x gs]
    cases g with
    | inp i =>
      show gval x _ (selG (offE n i) (Gate.inp i) (Gate.cst (0, 0))) :: _ = (bv (offE n i && x i), 0) :: _
      cases e : offE n i with
      | true => rfl
      | false => rfl
    | cst v => rfl
    | op f hf j k => rfl

theorem restrict_inp (n : Nat) : forall C : List Gate, InpOK (offE n) (restrict n C)
  | [] => True.intro
  | g :: gs => by
    refine And.intro ?_ (restrict_inp n gs)
    show gOK (offE n) (restrictG n g)
    cases g with
    | inp i =>
      show gOK (offE n) (selG (offE n i) (Gate.inp i) (Gate.cst (0, 0)))
      cases e : offE n i with
      | true => exact e
      | false => exact True.intro
    | cst v => exact True.intro
    | op f hf j k => exact True.intro

theorem restrict_len (n : Nat) : forall C : List Gate, (restrict n C).length = C.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (restrict_len n gs)

end Found.Pnp123

#print axioms Found.Pnp123.tr_vars
#print axioms Found.Pnp123.tr_ok
#print axioms Found.Pnp123.memN_of_mem
#print axioms Found.Pnp123.tr_snd_distinct
#print axioms Found.Pnp123.ok_selF
#print axioms Found.Pnp123.ok_nil
#print axioms Found.Pnp123.ok_nilnil
#print axioms Found.Pnp123.ok_one
#print axioms Found.Pnp123.cst_ok
#print axioms Found.Pnp123.inp_ok
#print axioms Found.Pnp123.ok_join
#print axioms Found.Pnp123.ok_cm
#print axioms Found.Pnp123.nthA_ok
#print axioms Found.Pnp123.apx_vars
#print axioms Found.Pnp123.allKL_vars
#print axioms Found.Pnp123.allKR_vars
#print axioms Found.Pnp123.out_vars
#print axioms Found.Pnp123.apx_dist
#print axioms Found.Pnp123.allKL_distinct
#print axioms Found.Pnp123.allKR_distinct
#print axioms Found.Pnp123.restrict_eval
#print axioms Found.Pnp123.restrict_inp
#print axioms Found.Pnp123.restrict_len
