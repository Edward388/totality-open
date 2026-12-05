/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 29. found/Pnp29 -- one time round of the tableau writer (CL3b, 10).

  Round code for time t (registers as in Pnp26; register 9 holds W ones, register 10 holds
  W - 1 ones, W = W' + 1):
    CLEAR 5; CLEAR 6; CLEAR 7; COPY 9 -> 5 (5 := W, the left cell of j = 0); push 1 on 7;
    body (window block of (t, 0), then 5, 6, 7 += 1); CLEAR 5; COPY 10 -> 2 (loop counter
    W - 1); JLOOP (cells 1 .. W - 1); push 1 on 3 and on 4 (t := t + 1).
  Proved: from registers 1, 2 empty, 3 = t, 4 = t + 1, 9 = W, 10 = W - 1 ones, the round runs
  as a fragment and leaves on register 0 the window clauses of (t, 0), (t, 1), ..., (t, W-1)
  in order (pushed), registers 3, 4 = t + 1, t + 2, registers 1, 2 empty, 9, 10 kept.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp28
import found.Pnp27

namespace Found.Pnp29

open Found.Pnp8 (window)
open Found.Pnp9 (nbV forR)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_app)
open Found.Pnp24 (cmp bits)
open Found.Pnp25 (encList bOps bOps_bits)
open Found.Pnp26
open Found.Pnp27 (clear copyF clear_run copy_run)
open Found.Pnp28

def rnd (k : Nat) (delta : List Bool -> Nat -> Bool) : List Ins :=
  seqI (clear 5) (seqI (clear 6) (seqI (clear 7) (seqI (copyF 9 1 5) (seqI [.push 7 true]
    (seqI (bodyC k delta) (seqI (clear 5) (seqI (copyF 10 1 2) (seqI (jloop k delta) [.push 3 true, .push 4 true]))))))))

theorem len_seq (p q : List Ins) : (seqI p q).length = p.length + q.length := by
  show (appI p (mapI (shift p.length) q)).length = _
  rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]

theorem len_body (k : Nat) (delta : List Bool -> Nat -> Bool) :
    (bodyC k delta).length = (cmp 1 0 (ops k delta)).length + 3 := by
  show (appI (cmp 1 0 (ops k delta)) (mapI _ incs)).length = _
  rw [Found.Pnp24.len_appI, Found.Pnp24.len_mapI]
  rfl

theorem len_jloop (k : Nat) (delta : List Bool -> Nat -> Bool) : (jloop k delta).length = (bodyC k delta).length + 2 := by
  show (appI (appI [_] (mapI (shift 1) (bodyC k delta))) [_]).length = _
  rw [Found.Pnp24.len_appI, Found.Pnp24.len_appI, Found.Pnp24.len_mapI]
  show 1 + (bodyC k delta).length + 1 = (bodyC k delta).length + 2
  rw [Nat.add_comm 1 (bodyC k delta).length]

theorem assoc10 (o a b c d e f g h i j : Nat) :
    o + a + b + c + d + e + f + g + h + i + j = o + (a + (b + (c + (d + (e + (f + (g + (h + (i + j))))))))) :=
  (Nat.add_assoc (o + a + b + c + d + e + f + g + h) i j).trans
  ((Nat.add_assoc (o + a + b + c + d + e + f + g) h (i + j)).trans
  ((Nat.add_assoc (o + a + b + c + d + e + f) g (h + (i + j))).trans
  ((Nat.add_assoc (o + a + b + c + d + e) f (g + (h + (i + j)))).trans
  ((Nat.add_assoc (o + a + b + c + d) e (f + (g + (h + (i + j))))).trans
  ((Nat.add_assoc (o + a + b + c) d (e + (f + (g + (h + (i + j)))))).trans
  ((Nat.add_assoc (o + a + b) c (d + (e + (f + (g + (h + (i + j))))))).trans
  ((Nat.add_assoc (o + a) b (c + (d + (e + (f + (g + (h + (i + j)))))))).trans
  (Nat.add_assoc o a (b + (c + (d + (e + (f + (g + (h + (i + j))))))))))))))))

theorem len_rnd (k : Nat) (delta : List Bool -> Nat -> Bool) :
    (rnd k delta).length = 2 + (2 + (2 + (9 + (1 + ((bodyC k delta).length + (2 + (9 + (((bodyC k delta).length + 2) + 2)))))))) := by
  show (seqI (clear 5) _).length = _
  rw [len_seq, len_seq, len_seq, len_seq, len_seq, len_seq, len_seq, len_seq, len_seq, len_jloop]
  rfl

/-- The window clauses of (t, j). -/
def X (k : Nat) (delta : List Bool -> Nat -> Bool) (W t j : Nat) : List (List (Bool × Found.Pnp9.V)) :=
  forR k fun b => window (nbV k W t j) (t + 1, (j, b)) (fun p => delta p b) (k + (k + k))

theorem ne_ge (i a : Nat) (hi : 11 <= i) (ha : a + 1 <= 11) : Nat.beq i a = false :=
  Found.Pnp2.beq_false_of_ne i a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (e ▸ hi)))

/-- The states of the round. -/
def st5 (W' : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  let x3 := upd (upd (upd x 5 []) 6 []) 7 []
  let x4 := upd x3 5 (tr (W' + 1) ++ x3 5)
  upd x4 7 (true :: x4 7)

def st8 (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  let x7 := upd (fB k delta (st5 W' x)) 5 []
  upd x7 2 (tr W' ++ x7 2)

/-- The steps of the round. -/
def rndCost (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) (x : Nat -> List Bool) : Nat :=
  2 * (x 5).length + 1 + (2 * (x 6).length + 1) + (2 * (x 7).length + 1) + (4 * (W' + 1) + 1 + (3 * (W' + 1) + 1)) + 1 +
    nbB k delta (st5 W' x) + (2 * (fB k delta (st5 W' x) 5).length + 1) + (4 * W' + 1 + (3 * W' + 1)) +
    steps 2 (nbB k delta) (fB k delta) (tr W') (st8 k delta W' x) + 2

/-- The registers after the round. -/
def rndF (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) (x : Nat -> List Bool) : Nat -> List Bool :=
  let x9 := iter 2 (fB k delta) (tr W') (st8 k delta W' x)
  upd (upd x9 3 (true :: x9 3)) 4 (true :: upd x9 3 (true :: x9 3) 4)

theorem rnd_run (prog : List Ins) (o k : Nat) (delta : List Bool -> Nat -> Bool) (W' t : Nat)
    (hf : Frag prog o (rnd k delta)) (x : Nat -> List Bool)
    (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = tr t) (h4 : x 4 = tr (t + 1))
    (h9 : x 9 = tr (W' + 1)) (h10 : x 10 = tr W') :
    Runs prog (rndCost k delta W' x) o x (o + (rnd k delta).length) (rndF k delta W' x) /\
      rndF k delta W' x 0 = revApp (encList (X k delta (W' + 1) t 0) ++ winJ k delta (W' + 1) t 1 W') (x 0) /\
      rndF k delta W' x 1 = [] /\ rndF k delta W' x 2 = [] /\ rndF k delta W' x 3 = tr (t + 1) /\
      rndF k delta W' x 4 = tr (t + 2) /\
      (forall i, 9 <= i -> rndF k delta W' x i = x i) := by
  -- the pieces of the code
  have g0 := frag_seq prog o _ _ hf
  have g1 := frag_seq prog _ _ _ g0.2
  have g2 := frag_seq prog _ _ _ g1.2
  have g3 := frag_seq prog _ _ _ g2.2
  have g4 := frag_seq prog _ _ _ g3.2
  have g5 := frag_seq prog _ _ _ g4.2
  have g6 := frag_seq prog _ _ _ g5.2
  have g7 := frag_seq prog _ _ _ g6.2
  have g8 := frag_seq prog _ _ _ g7.2
  -- the states
  let x1 := upd x 5 []
  let x2 := upd x1 6 []
  let x3 := upd x2 7 []
  let x4 := upd x3 5 (tr (W' + 1) ++ x3 5)
  let x5 := upd x4 7 (true :: x4 7)
  let x6 := fB k delta x5
  let x7 := upd x6 5 []
  let x8 := upd x7 2 (tr W' ++ x7 2)
  let x9 := iter 2 (fB k delta) (tr W') x8
  let x10 := upd (upd x9 3 (true :: x9 3)) 4 (true :: upd x9 3 (true :: x9 3) 4)
  have R1 := clear_run prog o 5 g0.1 (x 5) x rfl
  have R2 := clear_run prog _ 6 g1.1 (x1 6) x1 rfl
  have R3 := clear_run prog _ 7 g2.1 (x2 7) x2 rfl
  have R4 := copy_run prog _ 9 1 5 g3.1 rfl rfl rfl (W' + 1) x3 h9 h1
  have R5 : Runs prog 1 (o + 2 + 2 + 2 + 9) x4 (o + 2 + 2 + 2 + 9 + 1) x5 := by
    have i0 : nthI prog (o + 2 + 2 + 2 + 9) = some (.push 7 true) := g4.1 0 _ rfl
    show (run prog 0 (exec (Cfg.mk (o + 2 + 2 + 2 + 9) x4) (nthI prog (o + 2 + 2 + 2 + 9)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk (o + 2 + 2 + 2 + 9) x4) (nthI prog (o + 2 + 2 + 2 + 9)))).regs i = x5 i
    rw [i0]
    exact And.intro rfl (fun _ => rfl)
  have o5 : Ones x5 := ones_of x5 0 t (t + 1) (W' + 1) 0 1 h2 h3 h4 (app_nil'' (tr (W' + 1))) rfl rfl
  have R6 : Runs prog (nbB k delta x5) (o + 2 + 2 + 2 + 9 + 1) x5 (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length) x6 := by
    have r := body_run prog _ k delta g5.1 x5 h1 o5
    rw [len_body, ← Nat.add_assoc]
    exact r
  have R7 := clear_run prog _ 5 g6.1 (x6 5) x6 rfl
  have R8 := copy_run prog _ 10 1 2 g7.1 rfl rfl rfl W' x7 h10 h1
  have h82 : x8 2 = tr W' := by show tr W' ++ x 2 = tr W'; rw [h2, app_nil'']
  have J := jloop_run prog _ k delta (W' + 1) t W' 0 g8.1 x8 h1 h82 h3 h4 rfl rfl rfl
  have R10 : Runs prog 2 (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length) x9
      (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 2) x10 := by
    have i0 : nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 0) =
      some (.push 3 true) := g8.2 0 _ rfl
    have i1 : nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 1) =
      some (.push 4 true) := g8.2 1 _ rfl
    show (run prog 1 (exec (Cfg.mk _ x9) (nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 0)))).pc = _ /\
      forall i, (run prog 1 (exec (Cfg.mk _ x9) (nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 0)))).regs i = x10 i
    rw [i0]
    show (run prog 0 (exec (Cfg.mk _ _) (nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 1)))).pc = _ /\
      forall i, (run prog 0 (exec (Cfg.mk _ (upd x9 3 (true :: x9 3))) (nthI prog (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 1)))).regs i = x10 i
    rw [i1]
    exact And.intro rfl (fun _ => rfl)
  have J1 : Runs prog (steps 2 (nbB k delta) (fB k delta) (tr W') x8) (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9) x8
      (o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length) x9 := by
    have r := J.1
    rw [← len_jloop] at r
    exact r
  have all := runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _
    (runs_seq prog _ _ _ _ _ x _ _ R1 R2) R3) R4) R5) R6) R7) R8) J1) R10
  have ePC : o + 2 + 2 + 2 + 9 + 1 + (bodyC k delta).length + 2 + 9 + (jloop k delta).length + 2 = o + (rnd k delta).length := by
    rw [len_rnd, len_jloop]
    exact assoc10 o 2 2 2 9 1 (bodyC k delta).length 2 9 ((bodyC k delta).length + 2) 2
  rw [ePC] at all
  refine And.intro all ?_
  -- the register facts
  have c3 : cntOf x5 3 = t := by show (x 3).length = t; rw [h3, tr_len]
  have c4 : cntOf x5 4 = t + 1 := by show (x 4).length = t + 1; rw [h4, tr_len]
  have c5 : cntOf x5 5 = Found.Pnp9.leftIdx (W' + 1) 0 := by show (tr (W' + 1) ++ []).length = W' + 1; rw [app_nil'', tr_len]
  have hb := bOps_bits (cntOf x5) 3 4 5 6 7 k (W' + 1) t 0 delta c3 c4 c5 rfl rfl k
  refine And.intro ?_ (And.intro J.2.2.1 (And.intro J.2.2.2.1 (And.intro ?_ (And.intro ?_ ?_))))
  · show iter 2 (fB k delta) (tr W') x8 0 = _
    rw [J.2.1]
    show revApp (winJ k delta (W' + 1) t (0 + 1) W') (revApp (bits (cntOf x5) (bOps 3 4 5 6 7 k delta k)) (x 0)) = _
    rw [hb, ← revApp_app]
    rfl
  · show true :: iter 2 (fB k delta) (tr W') x8 3 = tr (t + 1); rw [J.2.2.2.2.1]; rfl
  · show true :: iter 2 (fB k delta) (tr W') x8 4 = tr (t + 2); rw [J.2.2.2.2.2.1]; rfl
  · intro i hi
    have hi8 : 8 <= i := Nat.le_trans (Nat.le_succ 8) hi
    show upd (upd x9 3 _) 4 _ i = x i
    have n4 : Nat.beq i 4 = false := Found.Pnp2.beq_false_of_ne i 4 (fun e => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n3 : Nat.beq i 3 = false := Found.Pnp2.beq_false_of_ne i 3 (fun e => Nat.lt_irrefl 3 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n2 : Nat.beq i 2 = false := Found.Pnp2.beq_false_of_ne i 2 (fun e => Nat.lt_irrefl 2 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n5 : Nat.beq i 5 = false := Found.Pnp2.beq_false_of_ne i 5 (fun e => Nat.lt_irrefl 5 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n6 : Nat.beq i 6 = false := Found.Pnp2.beq_false_of_ne i 6 (fun e => Nat.lt_irrefl 6 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n7 : Nat.beq i 7 = false := Found.Pnp2.beq_false_of_ne i 7 (fun e => Nat.lt_irrefl 7 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    have n0 : Nat.beq i 0 = false := Found.Pnp2.beq_false_of_ne i 0 (fun e => Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (e ▸ hi)))
    rw [upd_other _ 4 i _ n4, upd_other _ 3 i _ n3]
    show iter 2 (fB k delta) (tr W') x8 i = x i
    rw [J.2.2.2.2.2.2.2.2.2 i hi8]
    show upd x7 2 _ i = x i
    rw [upd_other _ 2 i _ n2]
    show upd x6 5 [] i = x i
    rw [upd_other _ 5 i _ n5]
    show upd (upd (upd (upd x5 0 _) 5 _) 6 _) 7 _ i = x i
    rw [upd_other _ 7 i _ n7, upd_other _ 6 i _ n6, upd_other _ 5 i _ n5, upd_other _ 0 i _ n0]
    show upd x4 7 _ i = x i
    rw [upd_other _ 7 i _ n7]
    show upd x3 5 _ i = x i
    rw [upd_other _ 5 i _ n5]
    show upd (upd (upd x 5 []) 6 []) 7 [] i = x i
    rw [upd_other _ 7 i _ n7, upd_other _ 6 i _ n6, upd_other _ 5 i _ n5]

/-- The round keeps every register from 9 on, whatever the registers hold. -/
theorem rndF_keep (k : Nat) (delta : List Bool -> Nat -> Bool) (W' : Nat) (x : Nat -> List Bool) (i : Nat) (hi : 9 <= i) :
    rndF k delta W' x i = x i := by
  have ne : forall a, a + 1 <= 9 -> Nat.beq i a = false := fun a ha =>
    Found.Pnp2.beq_false_of_ne i a (fun e => Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha (e ▸ hi)))
  have n0 := ne 0 (Nat.le_of_ble_eq_true rfl)
  have n2 := ne 2 (Nat.le_of_ble_eq_true rfl)
  have n3 := ne 3 (Nat.le_of_ble_eq_true rfl)
  have n4 := ne 4 (Nat.le_of_ble_eq_true rfl)
  have n5 := ne 5 (Nat.le_of_ble_eq_true rfl)
  have n6 := ne 6 (Nat.le_of_ble_eq_true rfl)
  have n7 := ne 7 (Nat.le_of_ble_eq_true rfl)
  show upd (upd (iter 2 (fB k delta) (tr W') (st8 k delta W' x)) 3 _) 4 _ i = x i
  rw [upd_other _ 4 i _ n4, upd_other _ 3 i _ n3, iter_keep k delta i (Nat.le_trans (Nat.le_succ 8) hi)]
  show upd (upd (fB k delta (st5 W' x)) 5 []) 2 _ i = x i
  rw [upd_other _ 2 i _ n2, upd_other _ 5 i _ n5]
  show upd (upd (upd (upd (st5 W' x) 0 _) 5 _) 6 _) 7 _ i = x i
  rw [upd_other _ 7 i _ n7, upd_other _ 6 i _ n6, upd_other _ 5 i _ n5, upd_other _ 0 i _ n0]
  show upd (upd (upd (upd (upd x 5 []) 6 []) 7 []) 5 _) 7 _ i = x i
  rw [upd_other _ 7 i _ n7, upd_other _ 5 i _ n5, upd_other _ 7 i _ n7, upd_other _ 6 i _ n6, upd_other _ 5 i _ n5]

end Found.Pnp29



#print axioms Found.Pnp29.len_seq
#print axioms Found.Pnp29.len_body
#print axioms Found.Pnp29.len_jloop
#print axioms Found.Pnp29.assoc10
#print axioms Found.Pnp29.len_rnd
#print axioms Found.Pnp29.ne_ge
#print axioms Found.Pnp29.rnd_run
#print axioms Found.Pnp29.rndF_keep
