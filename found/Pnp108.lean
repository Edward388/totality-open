/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 108. found/Pnp108 -- the interpolant of a cutting planes refutation (proof
  complexity ladder, step 2: cutting planes; Pudlak 1997).

  The axioms are split into A-lines (isA = true; their N side vanishes off the private A
  variables Q and their P side vanishes on the private B variables R) and B-lines (both sides
  vanish on Q). For a fixed assignment ap of the shared variables, interp p ap is an integer
  (a pair) per line of the proof p:
    A-axiom: (P part off Q at ap) + d - e;   B-axiom, x >= 0: 0;   x <= 1: 1 if x in Q, else 0;
    sum, multiple: sum, multiple;   division by c: floor division by c.
  Invariants, for every assignment a that agrees with ap on the shared variables:
    IA: if a satisfies A then N_Q(a) + E2 <= P_Q(a) + E1        (the Q part >= -E),
    IB: if a satisfies B then N_O(a) + e + E1 <= P_O(a) + d + E2 (the rest >= D + E).
  At the final line 0 >= 1 this gives: A satisfiable at ap -> E >= 0, and B satisfiable at
  ap -> E < 0. Proved:
    * vS_zero, vS_agree: parts with zero coefficients, parts on agreeing assignments;
    * interp_inv: both invariants for every line;
    * interp_A, interp_B: the two conclusions at the final line.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp107

namespace Found.Pnp108

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp97 (sumI_ext sumI_zero zero_mul')
open Found.Pnp98 (mul_add')
open Found.Pnp99 (mul_le_l')
open Found.Pnp102 (nth0 unitL Line val Holds DivOK CPProof falseLine)
open Found.Pnp105 (zdiv zdiv_low zdiv_high)
open Found.Pnp106 (sL sL_app sL_perm)
open Found.Pnp107 (vS vS_add vS_mul vS_nil vS_unit_le vS_unit_zero val_split coef_vS divA divB)
open Found.Pnp93 (add4)

def selP (b : Bool) (x y : Nat × Nat) : Nat × Nat := match b with | true => x | false => y

def nQ (Q : Nat -> Bool) (i : Nat) : Bool := !(Q i)

/-- The interpolant. -/
def interp (m : Nat) (F : List Line) (Q : Nat -> Bool) (isA : Line -> Bool) (ap : Nat -> Bool) :
    {L : Line} -> CPProof m F L -> Nat × Nat
  | _, .ax L _ => selP (isA L) (vS m (nQ Q) L.P ap + L.d, L.e) (0, 0)
  | _, .nonneg _ => (0, 0)
  | _, .le1 i => selP (Q i) (1, 0) (0, 0)
  | _, .add _ _ p q => ((interp m F Q isA ap p).1 + (interp m F Q isA ap q).1,
      (interp m F Q isA ap p).2 + (interp m F Q isA ap q).2)
  | _, .mul k _ p => (k * (interp m F Q isA ap p).1, k * (interp m F Q isA ap p).2)
  | _, .div c _ _ p _ => zdiv (c - 1) (interp m F Q isA ap p)

theorem vS_zero (m : Nat) (S : Nat -> Bool) (l : List Nat) (a : Nat -> Bool) (h : forall i, S i = true -> nth0 l i = 0) :
    vS m S l a = 0 := by
  show sumI _ m = 0
  rw [sumI_ext _ (fun _ => 0) ?_ m]
  · exact sumI_zero m
  · intro i
    show bv (S i) * (nth0 l i * bv (a i)) = 0
    cases e : S i with
    | false => exact zero_mul' _
    | true => rw [h i e, zero_mul']; rfl

theorem vS_agree (m : Nat) (S : Nat -> Bool) (l : List Nat) (a a' : Nat -> Bool)
    (h : forall i, i < m -> S i = true -> nth0 l i = 0 \/ a i = a' i) : vS m S l a = vS m S l a' := by
  refine Found.Pnp106.sumI_ext_lt _ _ m ?_
  intro i hi
  show bv (S i) * (nth0 l i * bv (a i)) = bv (S i) * (nth0 l i * bv (a' i))
  cases e : S i with
  | false =>
    show 0 * (nth0 l i * bv (a i)) = 0 * (nth0 l i * bv (a' i))
    rw [zero_mul', zero_mul']
  | true =>
    cases h i hi e with
    | inl z => rw [z, zero_mul', zero_mul']
    | inr q => rw [q]

/-- Conditions on the split of the axioms. -/
structure Split (m : Nat) (F : List Line) (Q R : Nat -> Bool) (isA : Line -> Bool) (SatA SatB : (Nat -> Bool) -> Prop) : Prop where
  holdA : forall L, L ∈ F -> isA L = true -> forall a, SatA a -> Holds m a L
  nA : forall L, L ∈ F -> isA L = true -> forall i, Q i = false -> nth0 L.N i = 0
  pA : forall L, L ∈ F -> isA L = true -> forall i, R i = true -> nth0 L.P i = 0
  holdB : forall L, L ∈ F -> isA L = false -> forall a, SatB a -> Holds m a L
  qB : forall L, L ∈ F -> isA L = false -> forall i, Q i = true -> nth0 L.P i = 0 /\ nth0 L.N i = 0

/-- a agrees with ap on the shared variables. -/
def Agree (m : Nat) (Q R : Nat -> Bool) (a ap : Nat -> Bool) : Prop :=
  forall i, i < m -> Q i = false -> R i = false -> a i = ap i

def IA (m : Nat) (Q : Nat -> Bool) (L : Line) (E : Nat × Nat) (a : Nat -> Bool) : Prop :=
  vS m Q L.N a + E.2 <= vS m Q L.P a + E.1

def IB (m : Nat) (Q : Nat -> Bool) (L : Line) (E : Nat × Nat) (a : Nat -> Bool) : Prop :=
  vS m (nQ Q) L.N a + L.e + E.1 <= vS m (nQ Q) L.P a + L.d + E.2

theorem pred_succ' : forall c : Nat, 1 <= c -> c - 1 + 1 = c
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => rfl

theorem interp_inv (m : Nat) (F : List Line) (Q R : Nat -> Bool) (isA : Line -> Bool) (SatA SatB : (Nat -> Bool) -> Prop)
    (hs : Split m F Q R isA SatA SatB) (ap : Nat -> Bool) (a : Nat -> Bool) (hag : Agree m Q R a ap) :
    forall (L : Line) (p : CPProof m F L),
      (SatA a -> IA m Q L (interp m F Q isA ap p) a) /\ (SatB a -> IB m Q L (interp m F Q isA ap p) a) := by
  intro L p
  induction p with
  | ax L h =>
    cases eA : isA L with
    | true =>
      have ei : interp m F Q isA ap (CPProof.ax L h) = (vS m (nQ Q) L.P ap + L.d, L.e) := by
        show selP (isA L) _ _ = _
        rw [eA]; rfl
      rw [ei]
      have nz : vS m (nQ Q) L.N a = 0 := vS_zero m _ _ a (fun i hi => hs.nA L h eA i (Found.Pnp91.not_true hi))
      have pe : vS m (nQ Q) L.P a = vS m (nQ Q) L.P ap := vS_agree m _ _ a ap (fun i him hi => by
        cases eR : R i with
        | true => exact Or.inl (hs.pA L h eA i eR)
        | false => exact Or.inr (hag i him (Found.Pnp91.not_true hi) eR))
      refine And.intro ?_ ?_
      · intro sa
        have ho : val m L.N a + L.e <= val m L.P a + L.d := hs.holdA L h eA a sa
        rw [val_split m Q L.N a, val_split m Q L.P a] at ho
        have ho' : vS m Q L.N a + vS m (nQ Q) L.N a + L.e <= vS m Q L.P a + vS m (nQ Q) L.P a + L.d := ho
        rw [nz, pe, Nat.add_zero] at ho'
        show vS m Q L.N a + L.e <= vS m Q L.P a + (vS m (nQ Q) L.P ap + L.d)
        rw [<- Nat.add_assoc]
        exact ho'
      · intro _
        show vS m (nQ Q) L.N a + L.e + (vS m (nQ Q) L.P ap + L.d) <= vS m (nQ Q) L.P a + L.d + L.e
        rw [nz, pe, Nat.zero_add, Nat.add_comm L.e]
        try exact Nat.le_refl _
    | false =>
      have ei : interp m F Q isA ap (CPProof.ax L h) = (0, 0) := by
        show selP (isA L) _ _ = _
        rw [eA]; rfl
      rw [ei]
      have pz : vS m Q L.P a = 0 := vS_zero m _ _ a (fun i hi => (hs.qB L h eA i hi).1)
      have nzz : vS m Q L.N a = 0 := vS_zero m _ _ a (fun i hi => (hs.qB L h eA i hi).2)
      refine And.intro ?_ ?_
      · intro _
        show vS m Q L.N a + 0 <= vS m Q L.P a + 0
        rw [pz, nzz]; exact Nat.le_refl 0
      · intro sb
        have ho : val m L.N a + L.e <= val m L.P a + L.d := hs.holdB L h eA a sb
        rw [val_split m Q L.N a, val_split m Q L.P a, pz, nzz, Nat.zero_add, Nat.zero_add] at ho
        show vS m (nQ Q) L.N a + L.e + 0 <= vS m (nQ Q) L.P a + L.d + 0
        exact ho
  | nonneg i =>
    refine And.intro (fun _ => ?_) (fun _ => ?_)
    · show vS m Q [] a + 0 <= vS m Q (unitL i) a + 0
      rw [vS_nil]; exact Nat.zero_le _
    · show vS m (nQ Q) [] a + 0 + 0 <= vS m (nQ Q) (unitL i) a + 0 + 0
      rw [vS_nil]; exact Nat.zero_le _
  | le1 i =>
    cases eq : Q i with
    | true =>
      have ei : interp m F Q isA ap (CPProof.le1 i : CPProof m F _) = (1, 0) := by
        show selP (Q i) _ _ = _
        rw [eq]; rfl
      rw [ei]
      refine And.intro (fun _ => ?_) (fun _ => ?_)
      · show vS m Q (unitL i) a + 0 <= vS m Q [] a + 1
        rw [vS_nil]; exact vS_unit_le m Q i a
      · show vS m (nQ Q) (unitL i) a + 0 + 1 <= vS m (nQ Q) [] a + 1 + 0
        rw [vS_nil, vS_unit_zero m (nQ Q) i a (by show (!(Q i)) = false; rw [eq]; rfl)]
        exact Nat.le_refl _
    | false =>
      have ei : interp m F Q isA ap (CPProof.le1 i : CPProof m F _) = (0, 0) := by
        show selP (Q i) _ _ = _
        rw [eq]; rfl
      rw [ei]
      refine And.intro (fun _ => ?_) (fun _ => ?_)
      · show vS m Q (unitL i) a + 0 <= vS m Q [] a + 0
        rw [vS_nil, vS_unit_zero m Q i a eq]; exact Nat.le_refl _
      · show vS m (nQ Q) (unitL i) a + 0 + 0 <= vS m (nQ Q) [] a + 1 + 0
        rw [vS_nil]; exact vS_unit_le m (nQ Q) i a
  | add A B p q ihp ihq =>
    refine And.intro (fun sa => ?_) (fun sb => ?_)
    · have h1 := ihp.1 sa
      have h2 := ihq.1 sa
      show vS m Q (Found.Pnp102.addL A.N B.N) a + ((interp m F Q isA ap p).2 + (interp m F Q isA ap q).2) <=
        vS m Q (Found.Pnp102.addL A.P B.P) a + ((interp m F Q isA ap p).1 + (interp m F Q isA ap q).1)
      rw [vS_add, vS_add, add4, add4 (vS m Q A.P a)]
      exact Nat.add_le_add h1 h2
    · have h1 := ihp.2 sb
      have h2 := ihq.2 sb
      show vS m (nQ Q) (Found.Pnp102.addL A.N B.N) a + (A.e + B.e) + ((interp m F Q isA ap p).1 + (interp m F Q isA ap q).1) <=
        vS m (nQ Q) (Found.Pnp102.addL A.P B.P) a + (A.d + B.d) + ((interp m F Q isA ap p).2 + (interp m F Q isA ap q).2)
      rw [vS_add, vS_add, add4 (vS m (nQ Q) A.N a), add4 (vS m (nQ Q) A.P a), add4 (vS m (nQ Q) A.N a + A.e),
        add4 (vS m (nQ Q) A.P a + A.d)]
      exact Nat.add_le_add h1 h2
  | mul k A p ih =>
    refine And.intro (fun sa => ?_) (fun sb => ?_)
    · have h1 := ih.1 sa
      show vS m Q (Found.Pnp102.mulL k A.N) a + k * (interp m F Q isA ap p).2 <=
        vS m Q (Found.Pnp102.mulL k A.P) a + k * (interp m F Q isA ap p).1
      rw [vS_mul, vS_mul, <- mul_add', <- mul_add']
      exact mul_le_l' h1 k
    · have h1 := ih.2 sb
      show vS m (nQ Q) (Found.Pnp102.mulL k A.N) a + k * A.e + k * (interp m F Q isA ap p).1 <=
        vS m (nQ Q) (Found.Pnp102.mulL k A.P) a + k * A.d + k * (interp m F Q isA ap p).2
      rw [vS_mul, vS_mul, <- mul_add', <- mul_add', <- mul_add', <- mul_add']
      exact mul_le_l' h1 k
  | div c A B p h ih =>
    cases c with
    | zero => exact absurd h.pos (Nat.not_succ_le_zero 0)
    | succ c' =>
      refine And.intro (fun sa => ?_) (fun sb => ?_)
      · have h1 := ih.1 sa
        show vS m Q B.N a + (interp m F Q isA ap p).2 <= vS m Q B.P a + (zdiv c' (interp m F Q isA ap p)).1
        exact divA c' _ _ _ _ _ _ _ (coef_vS m (c' + 1) Q A.P A.N B.P B.N a h.coef) h1
          (zdiv_high c' (interp m F Q isA ap p))
      · have h1 := ih.2 sb
        show vS m (nQ Q) B.N a + B.e + (zdiv c' (interp m F Q isA ap p)).1 <= vS m (nQ Q) B.P a + B.d + (interp m F Q isA ap p).2
        exact divB c' _ _ _ _ _ _ _ A.d A.e B.d B.e (coef_vS m (c' + 1) (nQ Q) A.P A.N B.P B.N a h.coef) h1 h.cst
          (zdiv_low c' (interp m F Q isA ap p))

/-- A satisfiable at ap: the interpolant of a refutation is >= 0. -/
theorem interp_A (m : Nat) (F : List Line) (Q R : Nat -> Bool) (isA : Line -> Bool) (SatA SatB : (Nat -> Bool) -> Prop)
    (hs : Split m F Q R isA SatA SatB) (ap : Nat -> Bool) (p : CPProof m F falseLine)
    (a : Nat -> Bool) (hag : Agree m Q R a ap) (sa : SatA a) :
    (interp m F Q isA ap p).2 <= (interp m F Q isA ap p).1 := by
  have t := (interp_inv m F Q R isA SatA SatB hs ap a hag falseLine p).1 sa
  have t' : vS m Q [] a + (interp m F Q isA ap p).2 <= vS m Q [] a + (interp m F Q isA ap p).1 := t
  rw [vS_nil, Nat.zero_add, Nat.zero_add] at t'
  exact t'

/-- B satisfiable at ap: the interpolant of a refutation is < 0. -/
theorem interp_B (m : Nat) (F : List Line) (Q R : Nat -> Bool) (isA : Line -> Bool) (SatA SatB : (Nat -> Bool) -> Prop)
    (hs : Split m F Q R isA SatA SatB) (ap : Nat -> Bool) (p : CPProof m F falseLine)
    (a : Nat -> Bool) (hag : Agree m Q R a ap) (sb : SatB a) :
    (interp m F Q isA ap p).1 + 1 <= (interp m F Q isA ap p).2 := by
  have t := (interp_inv m F Q R isA SatA SatB hs ap a hag falseLine p).2 sb
  have t' : vS m (nQ Q) [] a + 1 + (interp m F Q isA ap p).1 <= vS m (nQ Q) [] a + 0 + (interp m F Q isA ap p).2 := t
  rw [vS_nil] at t'
  have e1 : (0 : Nat) + 1 + (interp m F Q isA ap p).1 = (interp m F Q isA ap p).1 + 1 := by rw [Nat.zero_add, Nat.add_comm]
  have e2 : (0 : Nat) + 0 + (interp m F Q isA ap p).2 = (interp m F Q isA ap p).2 := by
    rw [Nat.zero_add]; try rw [Nat.zero_add]
  exact Nat.le_trans (Nat.le_of_eq e1.symm) (Nat.le_trans t' (Nat.le_of_eq e2))

end Found.Pnp108

#print axioms Found.Pnp108.vS_zero
#print axioms Found.Pnp108.vS_agree
#print axioms Found.Pnp108.pred_succ'
#print axioms Found.Pnp108.interp_inv
#print axioms Found.Pnp108.interp_A
#print axioms Found.Pnp108.interp_B
