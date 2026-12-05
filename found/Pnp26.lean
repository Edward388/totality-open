/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 26. found/Pnp26 -- the loop over cells j >= 1 for one time t (CL3b, 7).

  Registers (fixed numbers): 0 output, 1 scratch, 2 loop counter, 3 = t ones, 4 = t+1 ones,
  5 = j-1 ones (the left cell), 6 = j ones, 7 = j+1 ones. The body writes the window block
  of (t, j) (Pnp25) and then pushes a 1 on registers 5, 6, 7 (j becomes j+1). Proved:
    * every counter register of the window block is one of 3..7 (so the block's side
      conditions hold whenever those registers hold ones);
    * the body runs as a fragment;
    * after the loop has run over a counter of m bits from j = s + 1, the output holds the
      window clauses of (t, s+1), ..., (t, s+m) in order (reversed, as everything is
      pushed), and registers 5, 6, 7 hold s+m, s+m+1, s+m+2 ones.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp25

namespace Found.Pnp26

open Found.Pnp8 (window)
open Found.Pnp9 (nbV leftIdx forR)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter loop_run)
open Found.Pnp23 (tr tr_len mapI appI frag_app frag_app_l revApp_app)
open Found.Pnp24 (Op bits cost Good cmp block_run upd_upd)
open Found.Pnp25 (encList litOps patOps clauseOps bOps nbD dR bOps_bits)

/-! ## Counter registers of a block lie in 2..7 -/

def InR (R : Nat) : Prop := 2 <= R /\ R <= 7

def UnIn : List Op -> Prop
  | [] => True
  | .emit _ :: rest => UnIn rest
  | .un R :: rest => InR R /\ UnIn rest

theorem unIn_app : forall (A B : List Op), UnIn A -> UnIn B -> UnIn (A ++ B) := by
  intro A
  induction A with
  | nil => intro B _ hB; exact hB
  | cons op A ih =>
    intro B hA hB
    cases op with
    | emit w => exact ih B hA hB
    | un R => exact And.intro hA.1 (ih B hA.2 hB)

def DsIn : List (Nat × Nat) -> Prop
  | [] => True
  | (R, _) :: ds => InR R /\ DsIn ds

theorem dsIn_app : forall (A B : List (Nat × Nat)), DsIn A -> DsIn B -> DsIn (A ++ B) := by
  intro A
  induction A with
  | nil => intro B _ hB; exact hB
  | cons d A ih =>
    intro B hA hB
    cases d with
    | mk R b => exact And.intro hA.1 (ih B hA.2 hB)

theorem dsIn_dR (R : Nat) (h : InR R) : forall n b, DsIn (dR R b n) := by
  intro n
  induction n with
  | zero => intro b; exact True.intro
  | succ n ih => intro b; exact And.intro h (ih (b + 1))

theorem unIn_litOps (RT : Nat) (hT : InR RT) : forall (ds : List (Nat × Nat)) (p : List Bool), DsIn ds -> UnIn (litOps RT ds p) := by
  intro ds
  induction ds with
  | nil => intro p _; exact True.intro
  | cons d ds ih =>
    intro p hd
    cases d with
    | mk R b =>
      cases p with
      | nil => exact True.intro
      | cons q p => exact And.intro hT (And.intro hd.1 (ih p hd.2))

theorem unIn_clause (RT RT1 RJ : Nat) (hT : InR RT) (hT1 : InR RT1) (hJ : InR RJ) (ds : List (Nat × Nat)) (hd : DsIn ds)
    (dbit : Bool) (b : Nat) (p : List Bool) : UnIn (clauseOps RT RT1 RJ ds dbit b p) :=
  unIn_app _ _ (unIn_litOps RT hT ds p hd) (And.intro hT1 (And.intro hJ True.intro))

theorem unIn_pat (RT RT1 RJ : Nat) (hT : InR RT) (hT1 : InR RT1) (hJ : InR RJ) (ds : List (Nat × Nat)) (hd : DsIn ds)
    (d : List Bool -> Bool) (b : Nat) : forall ps, UnIn (patOps RT RT1 RJ ds d b ps) := by
  intro ps
  induction ps with
  | nil => exact True.intro
  | cons p ps ih => exact unIn_app _ _ (unIn_clause RT RT1 RJ hT hT1 hJ ds hd (d p) b p) ih

theorem in3 : InR 3 := And.intro (Nat.le_succ 2) (Nat.le_of_ble_eq_true rfl)
theorem in4 : InR 4 := And.intro (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
theorem in5 : InR 5 := And.intro (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
theorem in6 : InR 6 := And.intro (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
theorem in7 : InR 7 := And.intro (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 7)

def ops (k : Nat) (delta : List Bool -> Nat -> Bool) : List Op := bOps 3 4 5 6 7 k delta k

theorem unIn_ops (k : Nat) (delta : List Bool -> Nat -> Bool) : UnIn (ops k delta) := by
  have hd : DsIn (nbD 5 6 7 k) :=
    dsIn_app _ _ (dsIn_dR 5 in5 k 0) (dsIn_app _ _ (dsIn_dR 6 in6 k 0) (dsIn_dR 7 in7 k 0))
  have g : forall n, UnIn (bOps 3 4 5 6 7 k delta n) := by
    intro n
    induction n with
    | zero => exact True.intro
    | succ n ih => exact unIn_app _ _ ih (unIn_pat 3 4 6 in3 in4 in6 _ hd _ n _)
  exact g k

/-- The count of a register: its length. -/
def cntOf (x : Nat -> List Bool) (R : Nat) : Nat := (x R).length

/-- Registers 2..7 hold ones. -/
def Ones (x : Nat -> List Bool) : Prop := forall R, InR R -> x R = tr (cntOf x R)

theorem ne_lo (R : Nat) (h : InR R) (a : Nat) (ha : a < 2) : Nat.beq R a = false :=
  Found.Pnp2.beq_false_of_ne R a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (e ▸ h.1)))

theorem good_of (x : Nat -> List Bool) (hx : Ones x) : forall o, UnIn o -> Good 1 0 x (cntOf x) o := by
  intro o
  induction o with
  | nil => intro _; exact True.intro
  | cons op rest ih =>
    intro h
    cases op with
    | emit w => exact ih h
    | un R =>
      exact And.intro (And.intro (ne_lo R h.1 1 (Nat.lt_succ_self 1))
        (And.intro (ne_lo R h.1 0 (Nat.zero_lt_succ 1)) (hx R h.1))) (ih h.2)

theorem tr_cnt (x : Nat -> List Bool) (R n : Nat) (h : x R = tr n) : x R = tr (cntOf x R) := by
  show x R = tr (x R).length
  rw [h, tr_len]

theorem ones_of (x : Nat -> List Bool) (a2 a3 a4 a5 a6 a7 : Nat)
    (h2 : x 2 = tr a2) (h3 : x 3 = tr a3) (h4 : x 4 = tr a4) (h5 : x 5 = tr a5) (h6 : x 6 = tr a6) (h7 : x 7 = tr a7) :
    Ones x := by
  intro R hR
  match R, hR with
  | 0, h => exact False.elim (Nat.not_succ_le_zero 1 h.1)
  | 1, h => exact False.elim (Nat.not_succ_le_self 1 h.1)
  | 2, _ => exact tr_cnt x 2 a2 h2
  | 3, _ => exact tr_cnt x 3 a3 h3
  | 4, _ => exact tr_cnt x 4 a4 h4
  | 5, _ => exact tr_cnt x 5 a5 h5
  | 6, _ => exact tr_cnt x 6 a6 h6
  | 7, _ => exact tr_cnt x 7 a7 h7
  | n + 8, h => exact False.elim (Nat.not_succ_le_self 7 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 7 n)) h.2))

/-! ## The body: the window block, then j := j + 1 -/

def incs : List Ins := [.push 5 true, .push 6 true, .push 7 true]

def bodyC (k : Nat) (delta : List Bool -> Nat -> Bool) : List Ins :=
  appI (cmp 1 0 (ops k delta)) (mapI (shift (cmp 1 0 (ops k delta)).length) incs)

def y0 (k : Nat) (delta : List Bool -> Nat -> Bool) (x : Nat -> List Bool) : Nat -> List Bool :=
  upd x 0 (revApp (bits (cntOf x) (ops k delta)) (x 0))

def fB (k : Nat) (delta : List Bool -> Nat -> Bool) (x : Nat -> List Bool) : Nat -> List Bool :=
  let a := y0 k delta x
  let b := upd a 5 (true :: a 5)
  let c := upd b 6 (true :: b 6)
  upd c 7 (true :: c 7)

def nbB (k : Nat) (delta : List Bool -> Nat -> Bool) (x : Nat -> List Bool) : Nat := cost (cntOf x) (ops k delta) + 3

theorem body_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (hf : Frag prog o (bodyC k delta))
    (x : Nat -> List Bool) (hB : x 1 = []) (hx : Ones x) :
    Runs prog (nbB k delta x) o x (o + (cmp 1 0 (ops k delta)).length + 3) (fB k delta x) := by
  have f1 := frag_app_l prog o _ _ hf
  have f2 : Frag prog (o + (cmp 1 0 (ops k delta)).length) incs := frag_app prog o _ _ hf
  have r1 := block_run 1 0 prog rfl (cntOf x) (ops k delta) o x f1 hB (good_of x hx _ (unIn_ops k delta))
  have i0 : nthI prog (o + (cmp 1 0 (ops k delta)).length) = some (.push 5 true) := f2 0 _ rfl
  have i1 : nthI prog (o + (cmp 1 0 (ops k delta)).length + 1) = some (.push 6 true) := f2 1 _ rfl
  have i2 : nthI prog (o + (cmp 1 0 (ops k delta)).length + 2) = some (.push 7 true) := f2 2 _ rfl
  have r2 : Runs prog 3 (o + (cmp 1 0 (ops k delta)).length) (y0 k delta x) (o + (cmp 1 0 (ops k delta)).length + 3) (fB k delta x) := by
    show (run prog 2 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length) (y0 k delta x)) (nthI prog (o + (cmp 1 0 (ops k delta)).length)))).pc = _ /\
      forall i, (run prog 2 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length) (y0 k delta x)) (nthI prog (o + (cmp 1 0 (ops k delta)).length)))).regs i = _
    rw [i0]
    show (run prog 1 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length + 1) _) (nthI prog (o + (cmp 1 0 (ops k delta)).length + 1)))).pc = _ /\
      forall i, (run prog 1 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length + 1) (upd (y0 k delta x) 5 (true :: y0 k delta x 5))) (nthI prog (o + (cmp 1 0 (ops k delta)).length + 1)))).regs i = _
    rw [i1]
    show (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length + 2) _) (nthI prog (o + (cmp 1 0 (ops k delta)).length + 2)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + (cmp 1 0 (ops k delta)).length + 2)
        (upd (upd (y0 k delta x) 5 (true :: y0 k delta x 5)) 6 (true :: upd (y0 k delta x) 5 (true :: y0 k delta x 5) 6)))
        (nthI prog (o + (cmp 1 0 (ops k delta)).length + 2)))).regs i = _
    rw [i2]
    exact And.intro rfl (fun _ => rfl)
  exact runs_seq prog _ _ _ _ _ x _ _ r1 r2

/-! ## A loop with an invariant -/

theorem loop_inv (c : Nat) (nb : (Nat -> List Bool) -> Nat) (f : (Nat -> List Bool) -> (Nat -> List Bool))
    (P : (Nat -> List Bool) -> Prop) (prog : List Ins) (o bl ex : Nat)
    (hpop : nthI prog o = some (.pop c ex (o + 1) (o + 1)))
    (hjmp : nthI prog (o + 1 + bl) = some (.jmp o))
    (hbody : forall x, P x -> Runs prog (nb x) (o + 1) x (o + 1 + bl) (f x))
    (hkeep : forall x, f x c = x c)
    (hP1 : forall x b l, P x -> x c = b :: l -> P (upd x c l))
    (hP2 : forall x, P x -> P (f x)) :
    forall (l : List Bool) (x : Nat -> List Bool), x c = l -> P x ->
      Runs prog (steps c nb f l x) o x ex (iter c f l x) := by
  intro l
  induction l with
  | nil =>
    intro x hx _
    show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = ex /\
      forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = x i
    rw [hpop]
    show (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).pc = ex /\
      forall i, (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).regs i = x i
    rw [hx]
    exact And.intro rfl (fun _ => rfl)
  | cons b l ih =>
    intro x hx hPx
    have h1 : Runs prog 1 o x (o + 1) (upd x c l) := by
      show (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).pc = o + 1 /\
        forall i, (run prog 0 (exec (Cfg.mk o x) (nthI prog o))).regs i = upd x c l i
      rw [hpop]
      show (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).pc = o + 1 /\
        forall i, (popTo (Cfg.mk o x) c ex (o + 1) (o + 1) (x c)).regs i = upd x c l i
      rw [hx]
      cases b with
      | false => exact And.intro rfl (fun _ => rfl)
      | true => exact And.intro rfl (fun _ => rfl)
    have hP' := hP1 x b l hPx hx
    have h2 := hbody (upd x c l) hP'
    have h3 : Runs prog 1 (o + 1 + bl) (f (upd x c l)) o (f (upd x c l)) := by
      show (run prog 0 (exec (Cfg.mk (o + 1 + bl) (f (upd x c l))) (nthI prog (o + 1 + bl)))).pc = o /\
        forall i, (run prog 0 (exec (Cfg.mk (o + 1 + bl) (f (upd x c l))) (nthI prog (o + 1 + bl)))).regs i = f (upd x c l) i
      rw [hjmp]
      exact And.intro rfl (fun _ => rfl)
    have hc : f (upd x c l) c = l := (hkeep _).trans (upd_same x c l)
    have h4 := ih (f (upd x c l)) hc (hP2 _ hP')
    exact runs_seq prog _ _ o o ex x _ _
      (runs_seq prog _ _ o (o + 1 + bl) o x _ _ (runs_seq prog _ _ o (o + 1) (o + 1 + bl) x _ _ h1 h2) h3) h4

/-! ## What the j-loop writes -/

def winJ (k : Nat) (delta : List Bool -> Nat -> Bool) (W t : Nat) : Nat -> Nat -> List Bool
  | _, 0 => []
  | a, m + 1 => encList (forR k fun b => window (nbV k W t a) (t + 1, (a, b)) (fun p => delta p b) (k + (k + k))) ++
      winJ k delta W t (a + 1) m

theorem iter_spec (k : Nat) (delta : List Bool -> Nat -> Bool) (W t : Nat) :
    forall (m s : Nat) (x : Nat -> List Bool), x 2 = tr m -> x 3 = tr t -> x 4 = tr (t + 1) ->
      x 5 = tr s -> x 6 = tr (s + 1) -> x 7 = tr (s + 2) ->
      iter 2 (fB k delta) (tr m) x 0 = revApp (winJ k delta W t (s + 1) m) (x 0) /\
      iter 2 (fB k delta) (tr m) x 5 = tr (s + m) /\
      iter 2 (fB k delta) (tr m) x 6 = tr (s + 1 + m) /\
      iter 2 (fB k delta) (tr m) x 7 = tr (s + 2 + m) /\
      iter 2 (fB k delta) (tr m) x 1 = x 1 /\
      iter 2 (fB k delta) (tr m) x 3 = tr t /\
      iter 2 (fB k delta) (tr m) x 4 = tr (t + 1) := by
  intro m
  induction m with
  | zero => intro s x _ h3 h4 h5 h6 h7; exact And.intro rfl (And.intro h5 (And.intro h6 (And.intro h7 (And.intro rfl (And.intro h3 h4)))))
  | succ m ih =>
    intro s x _ h3 h4 h5 h6 h7
    have c3 : cntOf (upd x 2 (tr m)) 3 = t := by show (x 3).length = t; rw [h3, tr_len]
    have c4 : cntOf (upd x 2 (tr m)) 4 = t + 1 := by show (x 4).length = t + 1; rw [h4, tr_len]
    have c5 : cntOf (upd x 2 (tr m)) 5 = leftIdx W (s + 1) := by show (x 5).length = s; rw [h5, tr_len]
    have c6 : cntOf (upd x 2 (tr m)) 6 = s + 1 := by show (x 6).length = s + 1; rw [h6, tr_len]
    have c7 : cntOf (upd x 2 (tr m)) 7 = s + 1 + 1 := by show (x 7).length = s + 2; rw [h7, tr_len]
    have hb := bOps_bits (cntOf (upd x 2 (tr m))) 3 4 5 6 7 k W t (s + 1) delta c3 c4 c5 c6 c7 k
    have e0 : fB k delta (upd x 2 (tr m)) 0 =
        revApp (encList (forR k fun b => window (nbV k W t (s + 1)) (t + 1, (s + 1, b)) (fun p => delta p b) (k + (k + k)))) (x 0) := by
      show revApp (bits (cntOf (upd x 2 (tr m))) (bOps 3 4 5 6 7 k delta k)) (x 0) = _
      rw [hb]
    have r := ih (s + 1) (fB k delta (upd x 2 (tr m))) rfl h3 h4
      (congrArg (fun l => true :: l) h5) (congrArg (fun l => true :: l) h6) (congrArg (fun l => true :: l) h7)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro r.2.2.2.2.1 r.2.2.2.2.2))))
    · show iter 2 (fB k delta) (tr m) (fB k delta (upd x 2 (tr m))) 0 = _
      rw [r.1, e0, ← revApp_app]
      rfl
    · show iter 2 (fB k delta) (tr m) (fB k delta (upd x 2 (tr m))) 5 = tr (s + (m + 1))
      exact r.2.1.trans (congrArg tr (Nat.add_right_comm s 1 m))
    · show iter 2 (fB k delta) (tr m) (fB k delta (upd x 2 (tr m))) 6 = tr (s + 1 + (m + 1))
      exact r.2.2.1.trans (congrArg tr (Nat.add_right_comm (s + 1) 1 m))
    · show iter 2 (fB k delta) (tr m) (fB k delta (upd x 2 (tr m))) 7 = tr (s + 2 + (m + 1))
      exact r.2.2.2.1.trans (congrArg tr (Nat.add_right_comm (s + 2) 1 m))

end Found.Pnp26



#print axioms Found.Pnp26.unIn_app
#print axioms Found.Pnp26.dsIn_app
#print axioms Found.Pnp26.dsIn_dR
#print axioms Found.Pnp26.unIn_litOps
#print axioms Found.Pnp26.unIn_clause
#print axioms Found.Pnp26.unIn_pat
#print axioms Found.Pnp26.in3
#print axioms Found.Pnp26.unIn_ops
#print axioms Found.Pnp26.ne_lo
#print axioms Found.Pnp26.good_of
#print axioms Found.Pnp26.tr_cnt
#print axioms Found.Pnp26.ones_of
#print axioms Found.Pnp26.body_run
#print axioms Found.Pnp26.loop_inv
#print axioms Found.Pnp26.iter_spec
