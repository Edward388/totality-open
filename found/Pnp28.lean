/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 28. found/Pnp28 -- the cell loop as one fragment (CL3b, 9).

  Sequencing of code (seqI p q = p followed by q with q's jumps moved past p) and the cell
  loop JLOOP = [pop 2 -> exit / body], body (Pnp26), [jump back] as a fragment. Proved:
  from registers 3, 4, 5, 6, 7 holding t, t+1, s, s+1, s+2 ones, register 2 holding m ones
  and register 1 empty, JLOOP exits with the window clauses of (t, s+1) .. (t, s+m)
  pushed on register 0, registers 5, 6, 7 holding s+m, s+m+1, s+m+2 ones, registers 1, 3, 4
  as they were, register 2 empty, and every register from 8 on unchanged.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp26

namespace Found.Pnp28

open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI frag_app frag_app_l)
open Found.Pnp24 (cmp)
open Found.Pnp26

/-! ## Sequencing -/

def seqI (p q : List Ins) : List Ins := appI p (mapI (shift p.length) q)

theorem frag_seq (prog : List Ins) (o : Nat) (p q : List Ins) (h : Frag prog o (seqI p q)) :
    Frag prog o p /\ Frag prog (o + p.length) q :=
  And.intro (frag_app_l prog o _ _ h) (frag_app prog o _ _ h)

/-! ## The cell loop -/

def jloop (k : Nat) (delta : List Bool -> Nat -> Bool) : List Ins :=
  appI (appI [.pop 2 ((bodyC k delta).length + 2) 1 1] (mapI (shift 1) (bodyC k delta))) [.jmp 0]

/-- The loop invariant: scratch empty, registers 2..7 hold ones. -/
def Inv (x : Nat -> List Bool) : Prop := x 1 = [] /\ Ones x

theorem tr_cons_inv (n : Nat) (b : Bool) (l : List Bool) (h : b :: l = tr n) : l = tr (n - 1) := by
  cases n with
  | zero => cases h
  | succ n => exact (List.cons.inj h).2

theorem inv_pop (x : Nat -> List Bool) (b : Bool) (l : List Bool) (h : Inv x) (hx : x 2 = b :: l) : Inv (upd x 2 l) := by
  refine And.intro h.1 (ones_of _ (cntOf x 2 - 1) (cntOf x 3) (cntOf x 4) (cntOf x 5) (cntOf x 6) (cntOf x 7)
    ?_ (h.2 3 in3) (h.2 4 in4) (h.2 5 in5) (h.2 6 in6) (h.2 7 in7))
  show l = tr (cntOf x 2 - 1)
  exact tr_cons_inv _ b l (hx.symm.trans (h.2 2 (And.intro (Nat.le_refl 2) (Nat.le_of_ble_eq_true rfl))))

theorem inv_body (k : Nat) (delta : List Bool -> Nat -> Bool) (x : Nat -> List Bool) (h : Inv x) : Inv (fB k delta x) := by
  refine And.intro h.1 (ones_of _ (cntOf x 2) (cntOf x 3) (cntOf x 4) (cntOf x 5 + 1) (cntOf x 6 + 1) (cntOf x 7 + 1)
    (h.2 2 (And.intro (Nat.le_refl 2) (Nat.le_of_ble_eq_true rfl))) (h.2 3 in3) (h.2 4 in4) ?_ ?_ ?_)
  · exact congrArg (fun l => true :: l) (h.2 5 in5)
  · exact congrArg (fun l => true :: l) (h.2 6 in6)
  · exact congrArg (fun l => true :: l) (h.2 7 in7)

theorem iter_keep (k : Nat) (delta : List Bool -> Nat -> Bool) (i : Nat) (hi : 8 <= i) :
    forall (l : List Bool) (x : Nat -> List Bool), iter 2 (fB k delta) l x i = x i := by
  have ne : forall a, a + 1 <= 8 -> Nat.beq i a = false := fun a ha =>
    Found.Pnp2.beq_false_of_ne i a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (e ▸ hi)))
  have h0 := ne 0 (Nat.le_of_ble_eq_true rfl)
  have h2 := ne 2 (Nat.le_of_ble_eq_true rfl)
  have h5 := ne 5 (Nat.le_of_ble_eq_true rfl)
  have h6 := ne 6 (Nat.le_of_ble_eq_true rfl)
  have h7 := ne 7 (Nat.le_of_ble_eq_true rfl)
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show iter 2 (fB k delta) l (fB k delta (upd x 2 l)) i = x i
    rw [ih]
    show upd (upd (upd (upd (upd x 2 l) 0 _) 5 _) 6 _) 7 _ i = x i
    rw [upd_other _ 7 i _ h7, upd_other _ 6 i _ h6, upd_other _ 5 i _ h5, upd_other _ 0 i _ h0, upd_other _ 2 i _ h2]

theorem iter_two (k : Nat) (delta : List Bool -> Nat -> Bool) :
    forall (l : List Bool) (x : Nat -> List Bool), x 2 = l -> iter 2 (fB k delta) l x 2 = [] := by
  intro l
  induction l with
  | nil => intro x hx; exact hx
  | cons b l ih => intro x _; exact ih _ rfl

/-- JLOOP from o: the window clauses of (t, s+1) .. (t, s+m), then exit. -/
theorem jloop_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (W t m s : Nat)
    (hf : Frag prog o (jloop k delta)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h2 : x 2 = tr m) (h3 : x 3 = tr t) (h4 : x 4 = tr (t + 1))
    (h5 : x 5 = tr s) (h6 : x 6 = tr (s + 1)) (h7 : x 7 = tr (s + 2)) :
    Runs prog (steps 2 (nbB k delta) (fB k delta) (tr m) x) o x (o + ((bodyC k delta).length + 2))
      (iter 2 (fB k delta) (tr m) x) /\
    iter 2 (fB k delta) (tr m) x 0 = revApp (winJ k delta W t (s + 1) m) (x 0) /\
    iter 2 (fB k delta) (tr m) x 1 = [] /\ iter 2 (fB k delta) (tr m) x 2 = [] /\
    iter 2 (fB k delta) (tr m) x 3 = tr t /\ iter 2 (fB k delta) (tr m) x 4 = tr (t + 1) /\
    iter 2 (fB k delta) (tr m) x 5 = tr (s + m) /\ iter 2 (fB k delta) (tr m) x 6 = tr (s + 1 + m) /\
    iter 2 (fB k delta) (tr m) x 7 = tr (s + 2 + m) /\
    (forall i, 8 <= i -> iter 2 (fB k delta) (tr m) x i = x i) := by
  have fa := frag_app_l prog o _ _ hf
  have fb : Frag prog (o + 1) (bodyC k delta) := frag_app prog o [.pop 2 ((bodyC k delta).length + 2) 1 1] _ fa
  have i0 : nthI prog o = some (.pop 2 (o + ((bodyC k delta).length + 2)) (o + 1) (o + 1)) := fa 0 _ rfl
  have hl : (appI [.pop 2 ((bodyC k delta).length + 2) 1 1] (mapI (shift 1) (bodyC k delta))).length = 1 + (bodyC k delta).length := by
    rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]; rfl
  have i1 : nthI prog (o + 1 + (bodyC k delta).length) = some (.jmp o) := by
    have e := hf ((appI [.pop 2 ((bodyC k delta).length + 2) 1 1] (mapI (shift 1) (bodyC k delta))).length + 0) (.jmp 0)
      (Found.Pnp23.nthI_app_r _ [.jmp 0] 0)
    rw [hl, Nat.add_zero, ← Nat.add_assoc] at e
    exact e
  have hbody : forall y, Inv y -> Runs prog (nbB k delta y) (o + 1) y (o + 1 + (bodyC k delta).length) (fB k delta y) := by
    intro y hy
    have r := body_run prog (o + 1) k delta fb y hy.1 hy.2
    have e : (bodyC k delta).length = (cmp 1 0 (ops k delta)).length + 3 := by
      show (appI (cmp 1 0 (ops k delta)) (mapI _ incs)).length = _
      rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]
      rfl
    rw [e, ← Nat.add_assoc]
    exact r
  have hx : Inv x := And.intro h1 (ones_of x m t (t + 1) s (s + 1) (s + 2) h2 h3 h4 h5 h6 h7)
  have L := loop_inv 2 (nbB k delta) (fB k delta) Inv prog o (bodyC k delta).length (o + ((bodyC k delta).length + 2))
    i0 i1 hbody (fun _ => rfl) inv_pop (inv_body k delta) (tr m) x h2 hx
  have sp := iter_spec k delta W t m s x h2 h3 h4 h5 h6 h7
  exact And.intro L (And.intro sp.1 (And.intro (sp.2.2.2.2.1.trans h1) (And.intro (iter_two k delta (tr m) x h2)
    (And.intro sp.2.2.2.2.2.1 (And.intro sp.2.2.2.2.2.2 (And.intro sp.2.1 (And.intro sp.2.2.1 (And.intro sp.2.2.2.1
      (fun i hi => iter_keep k delta i hi (tr m) x)))))))))

end Found.Pnp28

#print axioms Found.Pnp28.frag_seq
#print axioms Found.Pnp28.tr_cons_inv
#print axioms Found.Pnp28.inv_pop
#print axioms Found.Pnp28.inv_body
#print axioms Found.Pnp28.iter_keep
#print axioms Found.Pnp28.iter_two
#print axioms Found.Pnp28.jloop_run
