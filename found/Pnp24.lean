/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 24. found/Pnp24 -- straight-line output blocks (CL3b, 5).

  A block is a list of output operations: emit a fixed bit list, or emit the unary code of
  the counter held in a register. It compiles to UNARY and EMIT fragments placed one after
  another. Proved: a compiled block, with its counters held in registers different from
  the scratch register B and the output register, pushes exactly the bits of the block
  (fixed lists and unary codes, in order) onto the output, in a step count that is a sum
  over the operations, and changes no other register. The window clauses of the tableau
  are such blocks (one per time and cell), written next.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp23

namespace Found.Pnp24

open Found.Pnp20
open Found.Pnp21
open Found.Pnp23

inductive Op where
  | emit : List Bool -> Op
  | un : Nat -> Op

variable (B out : Nat)

def code : Op -> List Ins
  | .emit w => emit out w
  | .un R => unary R B out

def cmp : List Op -> List Ins
  | [] => []
  | op :: rest => appI (code B out op) (mapI (shift (code B out op).length) (cmp rest))

/-- The bits of a block, with the counters cnt R. -/
def bits (cnt : Nat -> Nat) : List Op -> List Bool
  | [] => []
  | .emit w :: rest => w ++ bits cnt rest
  | .un R :: rest => Found.Pnp19.un (cnt R) ++ bits cnt rest

/-- The steps of a block. -/
def cost (cnt : Nat -> Nat) : List Op -> Nat
  | [] => 0
  | .emit w :: rest => w.length + cost cnt rest
  | .un R :: rest => (4 * cnt R + 1 + 1 + (3 * cnt R + 1)) + cost cnt rest

/-- Every counter register of the block is different from B and out and holds its count. -/
def Good (x : Nat -> List Bool) (cnt : Nat -> Nat) : List Op -> Prop
  | [] => True
  | .emit _ :: rest => Good x cnt rest
  | .un R :: rest => (Nat.beq R B = false /\ Nat.beq R out = false /\ x R = tr (cnt R)) /\ Good x cnt rest

theorem pushAll_eq (r : Nat) : forall (w : List Bool) (x : Nat -> List Bool) (i : Nat),
    pushAll x r w i = upd x r (revApp w (x r)) i := by
  intro w
  induction w with
  | nil =>
    intro x i
    show x i = selR (Nat.beq i r) (x r) (x i)
    cases h : Nat.beq i r with
    | false => rfl
    | true => rw [Found.Pnp2.beq_eq i r h]; rfl
  | cons b w ih =>
    intro x i
    show pushAll (upd x r (b :: x r)) r w i = _
    rw [ih, upd_same]
    show selR (Nat.beq i r) _ (upd x r (b :: x r) i) = selR (Nat.beq i r) _ (x i)
    cases h : Nat.beq i r with
    | true => rfl
    | false => rw [upd_other x r i _ h]; rfl

theorem upd_upd (x : Nat -> List Bool) (r : Nat) (a b : List Bool) :
    forall i, upd (upd x r a) r b i = upd x r b i := by
  intro i
  show selR (Nat.beq i r) b (upd x r a i) = selR (Nat.beq i r) b (x i)
  cases h : Nat.beq i r with
  | true => rfl
  | false => rw [upd_other x r i a h]

theorem good_upd (cnt : Nat -> Nat) (x : Nat -> List Bool) (v : List Bool) :
    forall ops, Good B out x cnt ops -> Good B out (upd x out v) cnt ops := by
  intro ops
  induction ops with
  | nil => intro _; exact True.intro
  | cons op rest ih =>
    cases op with
    | emit w => intro h; exact ih h
    | un R =>
      intro h
      exact And.intro (And.intro h.1.1 (And.intro h.1.2.1 ((upd_other x out R v h.1.2.1).trans h.1.2.2))) (ih h.2)

theorem frag_cons (prog : List Ins) (o : Nat) (op : Op) (rest : List Op) (h : Frag prog o (cmp B out (op :: rest))) :
    Frag prog o (code B out op) /\ Frag prog (o + (code B out op).length) (cmp B out rest) :=
  And.intro (frag_app_l prog o _ _ h) (frag_app prog o _ _ h)

theorem len_emit (r : Nat) : forall w : List Bool, (emit r w).length = w.length := by
  intro w
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (fun t => t + 1) ih

theorem len_appI : forall (p q : List Ins), (appI p q).length = p.length + q.length := by
  intro p
  induction p with
  | nil => intro q; exact (Nat.zero_add _).symm
  | cons a p ih =>
    intro q
    show (appI p q).length + 1 = (p.length + 1) + q.length
    rw [ih]; exact (Nat.succ_add _ _).symm

theorem len_mapI (g : Ins -> Ins) : forall p : List Ins, (mapI g p).length = p.length := by
  intro p
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fun t => t + 1) ih

/-- A compiled block pushes its bits onto out. -/
theorem block_run (prog : List Ins) (hBo : Nat.beq B out = false) (cnt : Nat -> Nat) :
    forall (ops : List Op) (o : Nat) (x : Nat -> List Bool), Frag prog o (cmp B out ops) ->
      x B = [] -> Good B out x cnt ops ->
      Runs prog (cost cnt ops) o x (o + (cmp B out ops).length) (upd x out (revApp (bits cnt ops) (x out))) := by
  intro ops
  induction ops with
  | nil =>
    intro o x _ _ _
    exact And.intro rfl (fun i => pushAll_eq out [] x i)
  | cons op rest ih =>
    intro o x hf hB hg
    have fc := frag_cons B out prog o op rest hf
    have hlen : (cmp B out (op :: rest)).length = (code B out op).length + (cmp B out rest).length := by
      show (appI (code B out op) (mapI (shift (code B out op).length) (cmp B out rest))).length = _
      rw [len_appI, len_mapI]
    cases op with
    | emit w =>
      have hcl : (code B out (.emit w)).length = w.length := len_emit out w
      have f2 : Frag prog (o + w.length) (cmp B out rest) := by rw [← hcl]; exact fc.2
      have r1 : Runs prog w.length o x (o + w.length) (upd x out (revApp w (x out))) := by
        have e := frag_emit_run prog out w o x fc.1
        exact And.intro e.1 (fun i => (e.2 i).trans (pushAll_eq out w x i))
      have hB' : upd x out (revApp w (x out)) B = [] := (upd_other x out B _ hBo).trans hB
      have r2 := ih (o + w.length) _ f2 hB' (good_upd B out cnt x _ rest hg)
      have r3 := runs_seq prog _ _ _ _ _ x _ _ r1 r2
      rw [hlen, hcl, ← Nat.add_assoc]
      refine And.intro r3.1 (fun i => (r3.2 i).trans ?_)
      rw [upd_upd, upd_same]
      show upd x out (revApp (bits cnt rest) (revApp w (x out))) i = upd x out (revApp (w ++ bits cnt rest) (x out)) i
      rw [revApp_app]
    | un R =>
      have hR := hg.1
      have hcl : (code B out (.un R)).length = 10 := rfl
      have f2 : Frag prog (o + 10) (cmp B out rest) := by rw [← hcl]; exact fc.2
      have r1 : Runs prog (4 * cnt R + 1 + 1 + (3 * cnt R + 1)) o x (o + 10)
          (upd x out (revApp (Found.Pnp19.un (cnt R)) (x out))) := by
        have e := unary_run prog o R B out fc.1 hR.1 hR.2.1 hBo (cnt R) x hR.2.2 hB
        refine And.intro e.1 (fun i => (e.2 i).trans ?_)
        rw [revApp_un]
      have hB' : upd x out (revApp (Found.Pnp19.un (cnt R)) (x out)) B = [] := (upd_other x out B _ hBo).trans hB
      have r2 := ih (o + 10) _ f2 hB' (good_upd B out cnt x _ rest hg.2)
      have r3 := runs_seq prog _ _ _ _ _ x _ _ r1 r2
      rw [hlen, hcl, ← Nat.add_assoc]
      refine And.intro r3.1 (fun i => (r3.2 i).trans ?_)
      rw [upd_upd, upd_same]
      show upd x out (revApp (bits cnt rest) (revApp (Found.Pnp19.un (cnt R)) (x out))) i =
        upd x out (revApp (Found.Pnp19.un (cnt R) ++ bits cnt rest) (x out)) i
      rw [revApp_app]

end Found.Pnp24

#print axioms Found.Pnp24.pushAll_eq
#print axioms Found.Pnp24.upd_upd
#print axioms Found.Pnp24.good_upd
#print axioms Found.Pnp24.frag_cons
#print axioms Found.Pnp24.len_emit
#print axioms Found.Pnp24.len_appI
#print axioms Found.Pnp24.len_mapI
#print axioms Found.Pnp24.block_run
