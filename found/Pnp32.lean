/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 32. found/Pnp32 -- the input pin clauses (CL3b, 13).

  A branching loop: pop the counter register c; empty -> exit, bit 0 -> body 0, bit 1 ->
  body 1; each body jumps back. With the input x held in register 13 (one bit per entry)
  and the cell of the first input bit in register 14 (ones), body v writes the pin clause
  [(v, (0, (j, 0)))] of the current cell j (a block, Pnp24) and pushes a one on 14.
  Proved:
    * the branching loop with an invariant (general: any two bodies, any registers);
    * from register 14 = s, the input loop pushes onto register 0 the encoding of the pin
      clauses of the input pins of x placed at cells s, s + 1, ..., in order:
      pinCl (inPins (inpOf s x)) (Pnp11, Pnp14);
    * it changes no register other than 0, 13 and 14.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp31
import found.Pnp14

namespace Found.Pnp32

open Found.Pnp9 (V)
open Found.Pnp11 (pinCl)
open Found.Pnp14 (inPins)
open Found.Pnp19 (un app_assoc')
open Found.Pnp20
open Found.Pnp21
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app)
open Found.Pnp24 (Op cmp bits cost Good block_run)
open Found.Pnp25 (encList encList_app)
open Found.Pnp26 (cntOf)
open Found.Pnp28 (seqI frag_seq)

/-! ## The branching loop -/

section
variable (c : Nat) (nb : Bool -> (Nat -> List Bool) -> Nat) (f : Bool -> (Nat -> List Bool) -> (Nat -> List Bool))

def steps2 : List Bool -> (Nat -> List Bool) -> Nat
  | [], _ => 1
  | b :: l, x => ((1 + nb b (upd x c l)) + 1) + steps2 l (f b (upd x c l))

def iter2 : List Bool -> (Nat -> List Bool) -> (Nat -> List Bool)
  | [], x => x
  | b :: l, x => iter2 l (f b (upd x c l))

theorem loop2_inv (P : (Nat -> List Bool) -> Prop) (prog : List Ins) (o z1 e0 e1 ex : Nat)
    (hpop : nthI prog o = some (.pop c ex (o + 1) z1))
    (hj0 : nthI prog e0 = some (.jmp o)) (hj1 : nthI prog e1 = some (.jmp o))
    (hb0 : forall x, P x -> Runs prog (nb false x) (o + 1) x e0 (f false x))
    (hb1 : forall x, P x -> Runs prog (nb true x) z1 x e1 (f true x))
    (hkeep : forall b x, f b x c = x c)
    (hP1 : forall x b l, P x -> x c = b :: l -> P (upd x c l))
    (hP2 : forall b x, P x -> P (f b x)) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l -> P x ->
      Runs prog (steps2 c nb f l x) o x ex (iter2 c f l x) := by
  intro l
  induction l with
  | nil =>
    intro x hx _
    show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = ex /\
      forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = x i
    rw [hpop]
    show (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).pc = ex /\
      forall i, (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | cons b l ih =>
    intro x hx hPx
    have hP' := hP1 x b l hPx hx
    have hc : f b (upd x c l) c = l := (hkeep b _).trans (upd_same x c l)
    have h4 := ih (f b (upd x c l)) hc (hP2 b _ hP')
    cases b with
    | false =>
      have h1 : Runs prog 1 o x (o + 1) (upd x c l) := by
        show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = o + 1 /\
          forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
        rw [hpop]
        show (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).pc = o + 1 /\
          forall i, (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).regs i = upd x c l i
        rw [hx]
        exact And.intro rfl (fun _ => rfl)
      have h2 := hb0 (upd x c l) hP'
      have h3 : Runs prog 1 e0 (f false (upd x c l)) o (f false (upd x c l)) := by
        show (run prog 0 (exec (Cfg.mk e0 (f false (upd x c l))) (nthI prog e0))).pc = o /\
          forall i, (run prog 0 (exec (Cfg.mk e0 (f false (upd x c l))) (nthI prog e0))).regs i = f false (upd x c l) i
        rw [hj0]
        exact And.intro rfl (fun _ => rfl)
      exact runs_seq prog _ _ o o ex x _ _
        (runs_seq prog _ _ o e0 o x _ _ (runs_seq prog _ _ o (o + 1) e0 x _ _ h1 h2) h3) h4
    | true =>
      have h1 : Runs prog 1 o x z1 (upd x c l) := by
        show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = z1 /\
          forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
        rw [hpop]
        show (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).pc = z1 /\
          forall i, (popTo (Cfg.mk o x) c ex (o + 1) z1 (x c)).regs i = upd x c l i
        rw [hx]
        exact And.intro rfl (fun _ => rfl)
      have h2 := hb1 (upd x c l) hP'
      have h3 : Runs prog 1 e1 (f true (upd x c l)) o (f true (upd x c l)) := by
        show (run prog 0 (exec (Cfg.mk e1 (f true (upd x c l))) (nthI prog e1))).pc = o /\
          forall i, (run prog 0 (exec (Cfg.mk e1 (f true (upd x c l))) (nthI prog e1))).regs i = f true (upd x c l) i
        rw [hj1]
        exact And.intro rfl (fun _ => rfl)
      exact runs_seq prog _ _ o o ex x _ _
        (runs_seq prog _ _ o e1 o x _ _ (runs_seq prog _ _ o z1 e1 x _ _ h1 h2) h3) h4
end

/-! ## Input pins -/

/-- The input pins of x placed at cells s, s + 1, .... -/
def inpOf : Nat -> List Bool -> List (Nat × Bool)
  | _, [] => []
  | s, b :: l => (s, b) :: inpOf (s + 1) l

def pOps (v : Bool) : List Op := [.emit [true, true, v, false], .un 14, .emit [false, false]]

theorem p_bits (cnt : Nat -> Nat) (v : Bool) (j : Nat) (h : cnt 14 = j) :
    bits cnt (pOps v) = encList [[(v, (0, (j, 0)))]] := by
  show [true, true, v, false] ++ (un (cnt 14) ++ ([false, false] ++ [])) = _
  rw [h]
  show true :: true :: v :: false :: (un j ++ ([false] ++ [false])) =
    true :: true :: v :: false :: (((un j ++ [false]) ++ [false]) ++ [])
  rw [app_nil'', app_assoc']

def pbody (v : Bool) : List Ins := seqI (cmp 1 0 (pOps v)) [.push 14 true]

def fp (v : Bool) (x : Nat -> List Bool) : Nat -> List Bool :=
  let y := upd x 0 (revApp (bits (cntOf x) (pOps v)) (x 0))
  upd y 14 (true :: y 14)

def nbp (v : Bool) (x : Nat -> List Bool) : Nat := cost (cntOf x) (pOps v) + 1

theorem pbody_run (prog : List Ins) (o s : Nat) (v : Bool) (hf : Frag prog o (pbody v)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h14 : x 14 = tr s) :
    Runs prog (nbp v x) o x (o + 17) (fp v x) := by
  have g := frag_seq prog o _ _ hf
  have hg : Good 1 0 x (cntOf x) (pOps v) :=
    And.intro (And.intro rfl (And.intro rfl (Found.Pnp26.tr_cnt x 14 s h14))) True.intro
  have r1 := block_run 1 0 prog rfl (cntOf x) (pOps v) o x g.1 h1 hg
  have i0 : nthI prog (o + (cmp 1 0 (pOps v)).length) = some (.push 14 true) := g.2 0 _ rfl
  have r2 : Runs prog 1 (o + (cmp 1 0 (pOps v)).length) (upd x 0 (revApp (bits (cntOf x) (pOps v)) (x 0)))
      (o + (cmp 1 0 (pOps v)).length + 1) (fp v x) := by
    show (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (pOps v)).length) _) (nthI prog (o + (cmp 1 0 (pOps v)).length)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (pOps v)).length)
        (upd x 0 (revApp (bits (cntOf x) (pOps v)) (x 0)))) (nthI prog (o + (cmp 1 0 (pOps v)).length)))).regs i = _
    rw [i0]
    exact And.intro rfl (fun _ => rfl)
  exact runs_seq prog _ _ _ _ _ x _ _ r1 r2

theorem fp_facts (v : Bool) (s : Nat) (x : Nat -> List Bool) (h1 : x 1 = []) (h14 : x 14 = tr s) :
    fp v x 0 = revApp (encList [[(v, (0, (s, 0)))]]) (x 0) /\ fp v x 1 = [] /\ fp v x 14 = tr (s + 1) := by
  have c14 : cntOf x 14 = s := by show (x 14).length = s; rw [h14, tr_len]
  refine And.intro ?_ (And.intro h1 ?_)
  · show revApp (bits (cntOf x) (pOps v)) (x 0) = _
    rw [p_bits (cntOf x) v s c14]
  · show true :: x 14 = tr (s + 1)
    rw [h14]
    rfl

theorem fp_keep (v : Bool) (x : Nat -> List Bool) (i : Nat) (h0 : Nat.beq i 0 = false) (h14 : Nat.beq i 14 = false) :
    fp v x i = x i :=
  (upd_other _ 14 i _ h14).trans (upd_other x 0 i _ h0)

/-! ## The input loop -/

def inLoop : List Ins :=
  appI (appI (appI (appI [.pop 13 37 1 19] (mapI (shift 1) (pbody false))) [.jmp 0]) (mapI (shift 19) (pbody true))) [.jmp 0]

theorem pIter : forall (l : List Bool) (s : Nat) (x : Nat -> List Bool), x 1 = [] -> x 14 = tr s ->
    iter2 13 fp l x 0 = revApp (encList (pinCl (inPins (inpOf s l)))) (x 0) := by
  intro l
  induction l with
  | nil => intro s x _ _; rfl
  | cons b l ih =>
    intro s x h1 h14
    have r := fp_facts b s (upd x 13 l) h1 h14
    show iter2 13 fp l (fp b (upd x 13 l)) 0 = _
    rw [ih (s + 1) _ r.2.1 r.2.2, r.1, <- revApp_app, <- encList_app]
    rfl

theorem pIter_keep (i : Nat) (h0 : Nat.beq i 0 = false) (h13 : Nat.beq i 13 = false) (h14 : Nat.beq i 14 = false) :
    forall (l : List Bool) (x : Nat -> List Bool), iter2 13 fp l x i = x i := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show iter2 13 fp l (fp b (upd x 13 l)) i = x i
    rw [ih, fp_keep b _ i h0 h14]
    exact upd_other x 13 i l h13

def Pp (x : Nat -> List Bool) : Prop := x 1 = [] /\ Exists fun s => x 14 = tr s

/-- The input loop from o: with the input l in register 13 and register 14 = s, it pushes
the encoding of the pin clauses of the input pins at cells s, s + 1, ... onto register 0. -/
theorem inLoop_run (prog : List Ins) (o s : Nat) (hf : Frag prog o inLoop) (l : List Bool) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h13 : x 13 = l) (h14 : x 14 = tr s) :
    Runs prog (steps2 13 nbp fp l x) o x (o + 37) (iter2 13 fp l x) /\
    iter2 13 fp l x 0 = revApp (encList (pinCl (inPins (inpOf s l)))) (x 0) := by
  have f2 := Found.Pnp23.frag_app_l prog o _ _ hf
  have f1 := Found.Pnp23.frag_app_l prog o _ _ f2
  have f0 := Found.Pnp23.frag_app_l prog o _ _ f1
  have fb1 : Frag prog (o + 19) (pbody true) := Found.Pnp23.frag_app prog o _ _ f2
  have fb0 : Frag prog (o + 1) (pbody false) := Found.Pnp23.frag_app prog o [.pop 13 37 1 19] _ f0
  have i0 : nthI prog o = some (.pop 13 (o + 37) (o + 1) (o + 19)) := hf 0 _ rfl
  have i1 : nthI prog (o + 1 + 17) = some (.jmp o) := hf 18 _ rfl
  have i2 : nthI prog (o + 19 + 17) = some (.jmp o) := hf 36 _ rfl
  have hb0 : forall y, Pp y -> Runs prog (nbp false y) (o + 1) y (o + 1 + 17) (fp false y) := by
    intro y hy
    exact Exists.elim hy.2 fun t ht => pbody_run prog (o + 1) t false fb0 y hy.1 ht
  have hb1 : forall y, Pp y -> Runs prog (nbp true y) (o + 19) y (o + 19 + 17) (fp true y) := by
    intro y hy
    exact Exists.elim hy.2 fun t ht => pbody_run prog (o + 19) t true fb1 y hy.1 ht
  have hP2 : forall b y, Pp y -> Pp (fp b y) := by
    intro b y hy
    exact Exists.elim hy.2 fun t ht => by
      have r := fp_facts b t y hy.1 ht
      exact And.intro r.2.1 (Exists.intro (t + 1) r.2.2)
  have L := loop2_inv 13 nbp fp Pp prog o (o + 19) (o + 1 + 17) (o + 19 + 17) (o + 37) i0 i1 i2 hb0 hb1
    (fun b y => fp_keep b y 13 rfl rfl) (fun y _ _ hy _ => hy) hP2 l x h13 (And.intro h1 (Exists.intro s h14))
  exact And.intro L (pIter l s x h1 h14)

end Found.Pnp32

#print axioms Found.Pnp32.loop2_inv
#print axioms Found.Pnp32.p_bits
#print axioms Found.Pnp32.pbody_run
#print axioms Found.Pnp32.fp_facts
#print axioms Found.Pnp32.fp_keep
#print axioms Found.Pnp32.pIter
#print axioms Found.Pnp32.pIter_keep
#print axioms Found.Pnp32.inLoop_run
