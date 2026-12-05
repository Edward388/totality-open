/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 34. found/Pnp34 -- glue for the whole tableau writer (CL3b, 15).

  Small facts used when the pieces Pnp30-Pnp33 are put one after another:
    * DROP r d: d single pops; from r holding n + d ones it leaves n ones in d steps;
    * a loop invariant carries over to the loop's end registers, and a loop's counter is
      empty at the end;
    * after the time loop from t over m rounds, registers 3, 4 hold t + m, t + m + 1 ones,
      and registers from 12 on are unchanged;
    * revApp twice is the identity, so a final MOVE of the reversed output gives the bits
      in order;
    * the CNF encoding of the tableau CNF of a Turing machine (Pnp11.full) is the window
      part, the boundary part, the accept clause and the pins, then the closing 0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp33

namespace Found.Pnp34

open Found.Pnp9 (V windows bounds tab)
open Found.Pnp11 (pinCl accCl full)
open Found.Pnp19 (encCNF encCl app_assoc')
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'')
open Found.Pnp25 (encList encList_app)
open Found.Pnp28 (seqI frag_seq)

/-! ## DROP -/

def dropI (r : Nat) : Nat -> List Ins
  | 0 => []
  | d + 1 => seqI [.pop r 1 1 1] (dropI r d)

theorem drop_run (prog : List Ins) (r : Nat) :
    forall (d o n : Nat) (x : Nat -> List Bool), Frag prog o (dropI r d) -> x r = tr (n + d) ->
      Runs prog d o x (o + d) (upd x r (tr n)) := by
  intro d
  induction d with
  | zero =>
    intro o n x _ hx
    refine And.intro rfl (fun i => ?_)
    show x i = selR (Nat.beq i r) (tr n) (x i)
    cases h : Nat.beq i r with
    | false => rfl
    | true =>
      have e : i = r := Found.Pnp2.beq_eq i r h
      rw [e, hx]
      rfl
  | succ d ih =>
    intro o n x hf hx
    have g := frag_seq prog o _ _ hf
    have i0 : nthI prog o = some (.pop r (o + 1) (o + 1) (o + 1)) := g.1 0 _ rfl
    have r1 : Runs prog 1 o x (o + 1) (upd x r (tr (n + d))) := by
      show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = o + 1 /\
        forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x r (tr (n + d)) i
      rw [i0]
      show (popTo (Cfg.mk o x) r (o + 1) (o + 1) (o + 1) (x r)).pc = o + 1 /\
        forall i, (popTo (Cfg.mk o x) r (o + 1) (o + 1) (o + 1) (x r)).regs i = upd x r (tr (n + d)) i
      rw [hx]
      exact And.intro rfl (fun _ => rfl)
    have r2 := ih (o + 1) n (upd x r (tr (n + d))) g.2 (upd_same x r _)
    have r3 := runs_seq prog _ _ _ _ _ x _ _ r1 r2
    rw [Nat.add_comm 1 d] at r3
    refine And.intro ?_ (fun i => (r3.2 i).trans (Found.Pnp24.upd_upd x r _ _ i))
    show (run prog (d + 1) (Cfg.mk o x)).pc = o + (d + 1)
    rw [r3.1, Nat.add_assoc, Nat.add_comm 1 d]

/-! ## Loops: invariants and the empty counter at the end -/

theorem iter_inv (c : Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) (Q : (Nat -> List Bool) -> Prop)
    (h : forall y l, Q y -> Q (f (upd y c l))) : forall l x, Q x -> Q (iter c f l x) := by
  intro l
  induction l with
  | nil => intro x hx; exact hx
  | cons b l ih => intro x hx; exact ih _ (h x l hx)

theorem iter_empty (c : Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool)) (hk : forall y, f y c = y c) :
    forall l x, x c = l -> iter c f l x c = [] := by
  intro l
  induction l with
  | nil => intro x hx; exact hx
  | cons b l ih => intro x _; exact ih _ ((hk _).trans (upd_same x c l))

/-! ## The time loop: the time registers and the registers from 12 on -/

theorem tIter_regs (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) :
    forall m t (x : Nat -> List Bool), x 1 = [] -> x 2 = [] -> x 3 = tr t -> x 4 = tr (t + 1) ->
      iter 11 (Found.Pnp29.rndF k delta W') (tr m) x 1 = [] /\
      iter 11 (Found.Pnp29.rndF k delta W') (tr m) x 3 = tr (t + m) /\
      iter 11 (Found.Pnp29.rndF k delta W') (tr m) x 4 = tr (t + m + 1) := by
  intro m
  induction m with
  | zero => intro t x h1 _ h3 h4; exact And.intro h1 (And.intro h3 h4)
  | succ m ih =>
    intro t x h1 h2 h3 h4
    have q := Found.Pnp30.rnd_facts k delta W' t (upd x 11 (tr m)) h1 h2 h3 h4
    have r := ih (t + 1) _ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    have e : t + 1 + m = t + (m + 1) := Nat.add_right_comm t 1 m
    rw [e] at r
    exact r

theorem tIter_keep (k : Nat) (delta : List Bool -> Nat -> Bool) (W' i : Nat) (hi : 12 <= i) :
    forall (l : List Bool) (x : Nat -> List Bool), iter 11 (Found.Pnp29.rndF k delta W') l x i = x i := by
  have h11 : Nat.beq i 11 = false :=
    Found.Pnp2.beq_false_of_ne i 11 (fun e => Nat.lt_irrefl 11 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11) (Eq.subst (motive := fun z => 12 <= z) e hi)))
  have h9 : 9 <= i := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hi
  intro l
  induction l with
  | nil => intro x; rfl
  | cons b l ih =>
    intro x
    show iter 11 (Found.Pnp29.rndF k delta W') l (Found.Pnp29.rndF k delta W' (upd x 11 l)) i = x i
    rw [ih, Found.Pnp29.rndF_keep k delta W' _ i h9]
    exact upd_other x 11 i l h11

/-! ## Reversing twice -/

theorem revApp_revApp : forall (A m n : List Bool), revApp (revApp A m) n = revApp m (A ++ n) := by
  intro A
  induction A with
  | nil => intro m n; rfl
  | cons b A ih => intro m n; exact ih (b :: m) n

theorem revApp_twice (A : List Bool) : revApp (revApp A []) [] = A := by
  rw [revApp_revApp, app_nil'']
  rfl

/-! ## The encoding of the whole CNF -/

theorem encCNF_eq : forall f : List (List (Bool × V)), encCNF f = encList f ++ [false] := by
  intro f
  induction f with
  | nil => rfl
  | cons c f ih =>
    show true :: (encCl c ++ encCNF f) = true :: ((encCl c ++ encList f) ++ [false])
    rw [ih, app_assoc']

theorem full_enc (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool))) :
    encCNF (full delta k W T ps) =
      encList (windows delta k W T) ++ (encList (bounds k W T) ++ (encList [accCl T] ++ (encList (pinCl ps) ++ [false]))) := by
  show encCNF ((windows delta k W T ++ bounds k W T) ++ ([accCl T] ++ pinCl ps)) = _
  rw [encCNF_eq, encList_app, encList_app, encList_app]
  show ((encList (windows delta k W T) ++ encList (bounds k W T)) ++ (encList [accCl T] ++ encList (pinCl ps))) ++ [false] = _
  rw [app_assoc', app_assoc', app_assoc']

end Found.Pnp34

#print axioms Found.Pnp34.drop_run
#print axioms Found.Pnp34.iter_inv
#print axioms Found.Pnp34.iter_empty
#print axioms Found.Pnp34.tIter_regs
#print axioms Found.Pnp34.tIter_keep
#print axioms Found.Pnp34.revApp_revApp
#print axioms Found.Pnp34.revApp_twice
#print axioms Found.Pnp34.encCNF_eq
#print axioms Found.Pnp34.full_enc
