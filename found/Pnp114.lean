/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 114. found/Pnp114 -- the interpolant as a monotone real circuit, with a size
  bound (proof complexity ladder, step 2: cutting planes; Pudlak 1997).

  compile turns a cutting planes proof p into a straight-line monotone real circuit whose
  output at a shared assignment ap is the interpolant interp p ap (Pnp108): an A-axiom becomes
  a chain of 2 m + 1 gates computing (d + sum of kappa_i x_i, e) with kappa_i >= 0, other axioms
  constants, and sum, multiple, floor division one gate each. Its size is at most
  (2 m + 1) * size p. Proved:
    * evalR_len, nthV_app_lt, nthV_app_len, evalR_app: evaluation of a concatenation whose
      first part only refers to itself (WFc);
    * addmul_mono, addf_mono, mulf_mono, divf_mono: the gates are monotone;
    * linG_val, linG_wf, linG_len: the linear chain;
    * compile_wf, compile_val, compile_len: the circuit, its value, its size.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp113

namespace Found.Pnp114

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp97 (sumI_ext)
open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp99 (mul_le_l' mul_assoc')
open Found.Pnp102 (nth0 Line CPProof)
open Found.Pnp105 (zle zdiv zdiv_mono)
open Found.Pnp107 (vS)
open Found.Pnp108 (interp selP nQ)
open Found.Pnp109 (zadd_mono zmul_mono)
open Found.Pnp113 (Mono2 Gate nthV gval evalR outV)
open Found.Pnp93 (add4)

/-- All references of every gate point to later (older) gates of the same list. -/
def refsLt (n : Nat) : Gate -> Prop
  | .inp _ => True
  | .cst _ => True
  | .op _ _ j k => j < n /\ k < n

def WFc : List Gate -> Prop
  | [] => True
  | g :: gs => refsLt gs.length g /\ WFc gs

theorem evalR_len (x : Nat -> Bool) : forall C : List Gate, (evalR x C).length = C.length
  | [] => rfl
  | _ :: gs => congrArg (· + 1) (evalR_len x gs)

theorem nthV_app_lt : forall (l1 l2 : List (Nat × Nat)) (j : Nat), j < l1.length -> nthV (l1 ++ l2) j = nthV l1 j
  | [], _, j, h => absurd h (Nat.not_lt_zero j)
  | _ :: _, _, 0, _ => rfl
  | _ :: l1, l2, j + 1, h => nthV_app_lt l1 l2 j (Nat.lt_of_succ_lt_succ h)

theorem nthV_app_len : forall (l1 l2 : List (Nat × Nat)) (j : Nat), nthV (l1 ++ l2) (l1.length + j) = nthV l2 j
  | [], l2, j => by
    show nthV l2 (0 + j) = nthV l2 j
    rw [Nat.zero_add]
  | a :: l1, l2, j => by
    show nthV (a :: (l1 ++ l2)) (l1.length + 1 + j) = nthV l2 j
    rw [Nat.add_right_comm]
    exact nthV_app_len l1 l2 j

theorem gval_app (x : Nat -> Bool) (l1 l2 : List (Nat × Nat)) (g : Gate) (h : refsLt l1.length g) :
    gval x (l1 ++ l2) g = gval x l1 g := by
  cases g with
  | inp i => rfl
  | cst v => rfl
  | op f hf j k =>
    show f (nthV (l1 ++ l2) j) (nthV (l1 ++ l2) k) = f (nthV l1 j) (nthV l1 k)
    rw [nthV_app_lt l1 l2 j h.1, nthV_app_lt l1 l2 k h.2]

theorem evalR_app (x : Nat -> Bool) (B : List Gate) : forall A : List Gate, WFc A -> evalR x (A ++ B) = evalR x A ++ evalR x B
  | [], _ => rfl
  | g :: A, h => by
    show gval x (evalR x (A ++ B)) g :: evalR x (A ++ B) = gval x (evalR x A) g :: (evalR x A ++ evalR x B)
    rw [evalR_app x B A h.2, gval_app x (evalR x A) (evalR x B) g (by rw [evalR_len]; exact h.1)]

/-- Gates. -/
def addmul (c : Nat) (u v : Nat × Nat) : Nat × Nat := (u.1 + c * v.1, u.2 + c * v.2)
def addf (u v : Nat × Nat) : Nat × Nat := (u.1 + v.1, u.2 + v.2)
def mulf (k : Nat) (u _v : Nat × Nat) : Nat × Nat := (k * u.1, k * u.2)
def divf (c' : Nat) (u _v : Nat × Nat) : Nat × Nat := zdiv c' u

theorem addmul_mono (c : Nat) : Mono2 (addmul c) := by
  intro u u' v v' h1 h2
  show (u.1 + c * v.1) + (u'.2 + c * v'.2) <= (u'.1 + c * v'.1) + (u.2 + c * v.2)
  rw [add4, add4 u'.1, <- mul_add', <- mul_add']
  exact Nat.add_le_add h1 (mul_le_l' h2 c)

theorem addf_mono : Mono2 addf := fun u u' v v' h1 h2 => zadd_mono u v u' v' h1 h2
theorem mulf_mono (k : Nat) : Mono2 (mulf k) := fun u u' _ _ h1 _ => zmul_mono k u u' h1
theorem divf_mono (c' : Nat) : Mono2 (divf c') := fun u u' _ _ h1 _ => zdiv_mono c' u u' h1

/-- The linear chain: value (d + sum_{t < i} kappa t * x_t, e). -/
def linG (kappa : Nat -> Nat) (d e : Nat) : Nat -> List Gate
  | 0 => [Gate.cst (d, e)]
  | i + 1 => Gate.op (addmul (kappa i)) (addmul_mono (kappa i)) 1 0 :: Gate.inp i :: linG kappa d e i

theorem linG_len (kappa : Nat -> Nat) (d e : Nat) : forall i, (linG kappa d e i).length = 2 * i + 1
  | 0 => rfl
  | i + 1 => by
    show (linG kappa d e i).length + 1 + 1 = 2 * (i + 1) + 1
    rw [linG_len kappa d e i, mul_add']

theorem linG_wf (kappa : Nat -> Nat) (d e : Nat) : forall i, WFc (linG kappa d e i)
  | 0 => And.intro True.intro True.intro
  | i + 1 => by
    refine And.intro ?_ (And.intro True.intro (linG_wf kappa d e i))
    show 1 < (linG kappa d e i).length + 1 /\ 0 < (linG kappa d e i).length + 1
    rw [linG_len]
    exact And.intro (Nat.succ_lt_succ (Nat.succ_pos _)) (Nat.succ_pos _)

theorem linG_val (x : Nat -> Bool) (kappa : Nat -> Nat) (d e : Nat) : forall i,
    nthV (evalR x (linG kappa d e i)) 0 = (d + sumI (fun t => kappa t * bv (x t)) i, e)
  | 0 => rfl
  | i + 1 => by
    show addmul (kappa i) (nthV (evalR x (linG kappa d e i)) 0) (bv (x i), 0) = _
    rw [linG_val x kappa d e i]
    show (d + sumI (fun t => kappa t * bv (x t)) i + kappa i * bv (x i), e + kappa i * 0) =
      (d + (sumI (fun t => kappa t * bv (x t)) i + kappa i * bv (x i)), e)
    rw [Nat.add_assoc]
    rfl

theorem len_app : forall (A B : List Gate), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_right_comm]

theorem refsLt_mono {n n' : Nat} (hn : n <= n') : forall g : Gate, refsLt n g -> refsLt n' g
  | .inp _, _ => True.intro
  | .cst _, _ => True.intro
  | .op _ _ _ _, h => And.intro (Nat.lt_of_lt_of_le h.1 hn) (Nat.lt_of_lt_of_le h.2 hn)

theorem wfc_app (B : List Gate) (hB : WFc B) : forall A : List Gate, WFc A -> WFc (A ++ B)
  | [], _ => hB
  | g :: A, h => by
    refine And.intro ?_ (wfc_app B hB A h.2)
    refine refsLt_mono ?_ g h.1
    exact Nat.le_trans (Nat.le_add_right A.length B.length) (Nat.le_of_eq (len_app A B).symm)

theorem mul_one' (n : Nat) : n * 1 = n := Nat.zero_add n

def selC (b : Bool) (x y : List Gate) : List Gate := match b with | true => x | false => y

/-- Weight of shared variable i in the A-axiom with P side P. -/
def kap (Q : Nat -> Bool) (P : List Nat) (i : Nat) : Nat := bv (nQ Q i) * nth0 P i

/-- The circuit of a cutting planes proof (gates newest first; the output is the head). -/
def compile (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) : {L : Line} -> CPProof m F L -> List Gate
  | _, .ax L _ => selC (isA L) (linG (kap Q L.P) L.d L.e m) [Gate.cst (0, 0)]
  | _, .nonneg _ => [Gate.cst (0, 0)]
  | _, .le1 i => [Gate.cst (selP (Q i) (1, 0) (0, 0))]
  | _, .add _ _ p q => Gate.op addf addf_mono 0 (compile m F Q isA p).length :: (compile m F Q isA p ++ compile m F Q isA q)
  | _, .mul k _ p => Gate.op (mulf k) (mulf_mono k) 0 0 :: compile m F Q isA p
  | _, .div c _ _ p _ => Gate.op (divf (c - 1)) (divf_mono (c - 1)) 0 0 :: compile m F Q isA p

theorem compile_pos (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) :
    forall (L : Line) (p : CPProof m F L), 0 < (compile m F Q isA p).length := by
  intro L p
  cases p with
  | ax L h =>
    show 0 < (selC (isA L) _ _).length
    cases isA L with
    | true => show 0 < (linG _ _ _ m).length; rw [linG_len]; exact Nat.succ_pos _
    | false => exact Nat.succ_pos 0
  | nonneg _ => exact Nat.succ_pos 0
  | le1 _ => exact Nat.succ_pos 0
  | add _ _ _ _ => exact Nat.succ_pos _
  | mul _ _ _ => exact Nat.succ_pos _
  | div _ _ _ _ _ => exact Nat.succ_pos _

theorem compile_wf (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) :
    forall (L : Line) (p : CPProof m F L), WFc (compile m F Q isA p) := by
  intro L p
  induction p with
  | ax L h =>
    show WFc (selC (isA L) _ _)
    cases isA L with
    | true => exact linG_wf _ _ _ m
    | false => exact And.intro True.intro True.intro
  | nonneg _ => exact And.intro True.intro True.intro
  | le1 _ => exact And.intro True.intro True.intro
  | add A B p q ihp ihq =>
    refine And.intro ?_ (wfc_app _ ihq _ ihp)
    have hp := compile_pos m F Q isA A p
    have hq := compile_pos m F Q isA B q
    show 0 < (compile m F Q isA p ++ compile m F Q isA q).length /\
      (compile m F Q isA p).length < (compile m F Q isA p ++ compile m F Q isA q).length
    rw [len_app]
    exact And.intro (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)) (Nat.add_le_add_left hq _)
  | mul k A p ih =>
    have hp := compile_pos m F Q isA A p
    exact And.intro (And.intro hp hp) ih
  | div c A B p h ih =>
    have hp := compile_pos m F Q isA A p
    exact And.intro (And.intro hp hp) ih

/-- The output of the circuit at the shared assignment ap is the interpolant. -/
theorem compile_val (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) (ap : Nat -> Bool) :
    forall (L : Line) (p : CPProof m F L), outV ap (compile m F Q isA p) = interp m F Q isA ap p := by
  intro L p
  induction p with
  | ax L h =>
    cases eA : isA L with
    | true =>
      have ec : compile m F Q isA (CPProof.ax L h) = linG (kap Q L.P) L.d L.e m := by
        show selC (isA L) _ _ = _
        rw [eA]; rfl
      have ei : interp m F Q isA ap (CPProof.ax L h) = (vS m (nQ Q) L.P ap + L.d, L.e) := by
        show selP (isA L) _ _ = _
        rw [eA]; rfl
      have es : sumI (fun t => kap Q L.P t * bv (ap t)) m = vS m (nQ Q) L.P ap :=
        sumI_ext _ _ (fun t => mul_assoc' _ _ _) m
      show nthV (evalR ap (compile m F Q isA (CPProof.ax L h))) 0 = _
      rw [ec, ei, linG_val, es, Nat.add_comm L.d]
    | false =>
      have ec : compile m F Q isA (CPProof.ax L h) = [Gate.cst (0, 0)] := by
        show selC (isA L) _ _ = _
        rw [eA]; rfl
      have ei : interp m F Q isA ap (CPProof.ax L h) = (0, 0) := by
        show selP (isA L) _ _ = _
        rw [eA]; rfl
      show nthV (evalR ap (compile m F Q isA (CPProof.ax L h))) 0 = _
      rw [ec, ei]
      rfl
  | nonneg _ => rfl
  | le1 _ => rfl
  | add A B p q ihp ihq =>
    have hp := compile_pos m F Q isA A p
    have e1 : nthV (evalR ap (compile m F Q isA p) ++ evalR ap (compile m F Q isA q)) 0 =
        nthV (evalR ap (compile m F Q isA p)) 0 :=
      nthV_app_lt _ _ 0 (by rw [evalR_len]; exact hp)
    have e2 : nthV (evalR ap (compile m F Q isA p) ++ evalR ap (compile m F Q isA q)) (compile m F Q isA p).length =
        nthV (evalR ap (compile m F Q isA q)) 0 := by
      have t := nthV_app_len (evalR ap (compile m F Q isA p)) (evalR ap (compile m F Q isA q)) 0
      rw [evalR_len] at t
      exact t
    show addf (nthV (evalR ap (compile m F Q isA p ++ compile m F Q isA q)) 0)
      (nthV (evalR ap (compile m F Q isA p ++ compile m F Q isA q)) (compile m F Q isA p).length) = _
    rw [evalR_app ap _ _ (compile_wf m F Q isA A p), e1, e2]
    have ihp' : nthV (evalR ap (compile m F Q isA p)) 0 = interp m F Q isA ap p := ihp
    have ihq' : nthV (evalR ap (compile m F Q isA q)) 0 = interp m F Q isA ap q := ihq
    rw [ihp', ihq']
    rfl
  | mul k A p ih =>
    have ih' : nthV (evalR ap (compile m F Q isA p)) 0 = interp m F Q isA ap p := ih
    show mulf k (nthV (evalR ap (compile m F Q isA p)) 0) (nthV (evalR ap (compile m F Q isA p)) 0) = _
    rw [ih']
    rfl
  | div c A B p h ih =>
    have ih' : nthV (evalR ap (compile m F Q isA p)) 0 = interp m F Q isA ap p := ih
    show divf (c - 1) (nthV (evalR ap (compile m F Q isA p)) 0) (nthV (evalR ap (compile m F Q isA p)) 0) = _
    rw [ih']
    rfl

theorem one_le_odd (m : Nat) : 1 <= (2 * m + 1) * 1 := by
  rw [mul_one']
  exact Nat.le_add_left 1 (2 * m)

/-- Size: at most (2 m + 1) gates per proof line. -/
theorem compile_len (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) :
    forall (L : Line) (p : CPProof m F L), (compile m F Q isA p).length <= (2 * m + 1) * p.size := by
  intro L p
  induction p with
  | ax L h =>
    show (selC (isA L) _ _).length <= (2 * m + 1) * 1
    cases isA L with
    | true =>
      show (linG _ _ _ m).length <= _
      rw [linG_len, mul_one']
      exact Nat.le_refl _
    | false => exact one_le_odd m
  | nonneg _ => exact one_le_odd m
  | le1 _ => exact one_le_odd m
  | add A B p q ihp ihq =>
    show (compile m F Q isA p ++ compile m F Q isA q).length + 1 <= (2 * m + 1) * (p.size + q.size + 1)
    rw [len_app, mul_add', mul_add']
    exact Nat.add_le_add (Nat.add_le_add ihp ihq) (one_le_odd m)
  | mul k A p ih =>
    show (compile m F Q isA p).length + 1 <= (2 * m + 1) * (p.size + 1)
    rw [mul_add']
    exact Nat.add_le_add ih (one_le_odd m)
  | div c A B p h ih =>
    show (compile m F Q isA p).length + 1 <= (2 * m + 1) * (p.size + 1)
    rw [mul_add']
    exact Nat.add_le_add ih (one_le_odd m)

end Found.Pnp114

#print axioms Found.Pnp114.evalR_len
#print axioms Found.Pnp114.nthV_app_lt
#print axioms Found.Pnp114.nthV_app_len
#print axioms Found.Pnp114.gval_app
#print axioms Found.Pnp114.evalR_app
#print axioms Found.Pnp114.addmul_mono
#print axioms Found.Pnp114.addf_mono
#print axioms Found.Pnp114.mulf_mono
#print axioms Found.Pnp114.divf_mono
#print axioms Found.Pnp114.linG_len
#print axioms Found.Pnp114.linG_wf
#print axioms Found.Pnp114.linG_val
#print axioms Found.Pnp114.len_app
#print axioms Found.Pnp114.refsLt_mono
#print axioms Found.Pnp114.wfc_app
#print axioms Found.Pnp114.mul_one'
#print axioms Found.Pnp114.compile_pos
#print axioms Found.Pnp114.compile_wf
#print axioms Found.Pnp114.compile_val
#print axioms Found.Pnp114.one_le_odd
#print axioms Found.Pnp114.compile_len
