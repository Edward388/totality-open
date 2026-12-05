/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 74. found/Pnp74 -- the verifier program V_f on the register machine (toward
  search-to-decision on the register machine, open lemma O5rm).

  For a program F computing f, vP F reads enc t s from register 13, with t meant to be
  enc z (enc p u), and accepts when |s| <= |u| and f (p ++ s) = z. Layout (registers):
    UNENC 13 -> 17; MOVE 17 -> 18; UNENC 18 -> 19 (z reversed); UNENC 18 -> 20 (p reversed,
    18 = u); MOVE 13 -> 21; LCHK 21 18 45 (fail -> end handler); MOVE 20 -> 45 (45 = p ++ s);
    F relocated by 32 (input 45, output 48); MOVE 19 -> 22 (z); EQ 22 48 16; jmp end;
    fail handler: push 16 false.
  vF f a is the bit it leaves, defined on every input. Proved:
    * spec forms of UNENC, MOVE, LCHK with frame conditions;
    * v_run: on every input a, vP F ends at its end within
      10 (4 |a| + 4) + pe eF |a| steps with outBit of register 16 = vF f a.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp73
import found.Owf4

namespace Found.Pnp74

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other nthI run revApp move)
open Found.Pnp21 (Frag Runs runs_seq shift frag_move_run)
open Found.Pnp23 (appI mapI frag_app frag_app_l)
open Found.Pnp59 (inpR inpR_13 inpR_other frag_self)
open Found.Pnp67 (relocP)
open Found.Pnp69 (relocP_len call_run)
open Found.Pnp70 (run1_push run1_jmp nsym bsel eqP eqAt_of_frag eq_run EqOut)
open Found.Pnp71 (unencP unAt_of_frag UnAt)
open Found.Pnp72 (unG unN unN_le unenc_gen fin)
open Found.Pnp73 (lchkP lcAt_of_frag LcAt lc lcN lcN_le lchk_run fin3)
open Found.Owf1 (beqL)
open Found.Owf4 (outBit CompRM)

/-! ## the program -/

def seqI (p q : List Ins) : List Ins := appI p (mapI (shift p.length) q)

theorem fragHT (prog : List Ins) (o : Nat) (p q : List Ins) (h : Frag prog o (seqI p q)) :
    Frag prog o p /\ Frag prog (o + p.length) q :=
  And.intro (frag_app_l prog o p _ h) (frag_app prog o p q h)

def t11 : List Ins := seqI [.jmp 2] [.push 16 false]
def t10 : List Ins := seqI (eqP 22 48 16) t11
def t9 : List Ins := seqI (move 19 22) t10
def t8 (F : List Ins) : List Ins := seqI (relocP 32 F) t9
def t7 (F : List Ins) : List Ins := seqI (move 20 45) (t8 F)
def t6 (F : List Ins) : List Ins := seqI (lchkP 21 18 45 (25 + F.length)) (t7 F)
def t5 (F : List Ins) : List Ins := seqI (move 13 21) (t6 F)
def t4 (F : List Ins) : List Ins := seqI (unencP 18 20) (t5 F)
def t3 (F : List Ins) : List Ins := seqI (unencP 18 19) (t4 F)
def t2 (F : List Ins) : List Ins := seqI (move 17 18) (t3 F)
def vP (F : List Ins) : List Ins := seqI (unencP 13 17) (t2 F)

theorem appI_len : forall p q : List Ins, (appI p q).length = p.length + q.length
  | [], q => (Nat.zero_add q.length).symm
  | _ :: p, q => by
    show (appI p q).length + 1 = p.length + 1 + q.length
    rw [appI_len p q, Nat.add_right_comm]

theorem mapI_len (g : Ins -> Ins) : forall p : List Ins, (mapI g p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (mapI_len g p)

theorem seqI_len (p q : List Ins) : (seqI p q).length = p.length + q.length := by
  show (appI p (mapI (shift p.length) q)).length = _
  rw [appI_len, mapI_len]

theorem vP_len (F : List Ins) : (vP F).length = 43 + F.length + 5 + 7 + 2 := by
  show (seqI (unencP 13 17) (t2 F)).length = _
  rw [seqI_len]; show 7 + (seqI (move 17 18) (t3 F)).length = _
  rw [seqI_len]; show 7 + (5 + (seqI (unencP 18 19) (t4 F)).length) = _
  rw [seqI_len]; show 7 + (5 + (7 + (seqI (unencP 18 20) (t5 F)).length)) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (seqI (move 13 21) (t6 F)).length))) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (5 + (seqI (lchkP 21 18 45 (25 + F.length)) (t7 F)).length)))) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (5 + (7 + (seqI (move 20 45) (t8 F)).length))))) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (5 + (7 + (5 + (seqI (relocP 32 F) t9).length)))))) = _
  rw [seqI_len, relocP_len]; show 7 + (5 + (7 + (7 + (5 + (7 + (5 + (F.length + (seqI (move 19 22) t10).length))))))) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (5 + (7 + (5 + (F.length + (5 + (seqI (eqP 22 48 16) t11).length)))))))) = _
  rw [seqI_len]; show 7 + (5 + (7 + (7 + (5 + (7 + (5 + (F.length + (5 + (7 + (seqI [.jmp 2] [.push 16 false]).length))))))))) = _
  rw [seqI_len]
  show 7 + (5 + (7 + (7 + (5 + (7 + (5 + (F.length + 14))))))) = 43 + F.length + 14
  repeat rw [← Nat.add_assoc]

theorem ar1 (n : Nat) : 31 + (25 + n) = 43 + n + 5 + 7 + 1 := by
  rw [← Nat.add_assoc, Nat.add_comm 43 n, Nat.add_comm (31 + 25) n]

/-! ## the function computed -/

def selB : Bool -> Bool -> Bool -> Bool
  | true, a, _ => a
  | false, _, b => b

def vF (f : List Bool -> List Bool) (a : List Bool) : Bool :=
  selB (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).1
    (beqL (revApp (unG (revApp (unG a []).1 []) []).1 [])
      (f (revApp (unG (unG (revApp (unG a []).1 []) []).2 []).1
        (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).2.2.2)))
    false

/-! ## spec forms -/

theorem unenc_spec (prog : List Ins) (o S X : Nat) (hu : UnAt prog o S X) (hSX : Nat.beq S X = false)
    (s acc : List Bool) (x : Nat -> List Bool) (hs : x S = s) (hx : x X = acc) :
    Exists fun y => Runs prog (unN s) o x (o + 7) y /\ y S = (unG s acc).2 /\ y X = (unG s acc).1 /\
      (forall i, Nat.beq i S = false -> Nat.beq i X = false -> y i = x i) := by
  have r := unenc_gen prog o S X hu hSX s x hs
  rw [hx] at r
  refine Exists.intro _ (And.intro r (And.intro ?_ (And.intro (upd_same _ X _) ?_)))
  · show upd (upd x S (unG s acc).2) X (unG s acc).1 S = _
    rw [upd_other _ X S _ hSX, upd_same]
  · intro i hi1 hi2
    show upd (upd x S (unG s acc).2) X (unG s acc).1 i = x i
    rw [upd_other _ X i _ hi2, upd_other _ S i _ hi1]

theorem move_spec (prog : List Ins) (o r s : Nat) (hf : Frag prog o (move r s)) (hrs : Nat.beq r s = false)
    (l m : List Bool) (x : Nat -> List Bool) (hl : x r = l) (hm : x s = m) :
    Exists fun y => Runs prog (3 * l.length + 1) o x (o + 5) y /\ y r = [] /\ y s = revApp l m /\
      (forall i, Nat.beq i r = false -> Nat.beq i s = false -> y i = x i) := by
  have h := frag_move_run prog o r s hf hrs l m x hl hm
  exact Exists.intro _ (And.intro (And.intro h.1 (fun _ => rfl)) h.2)

theorem lchk_spec (prog : List Ins) (o T U D fl : Nat) (hl : LcAt prog o T U D fl)
    (hTU : Nat.beq T U = false) (hTD : Nat.beq T D = false) (hUD : Nat.beq U D = false)
    (t u d : List Bool) (x : Nat -> List Bool) (ht : x T = t) (hu : x U = u) (hd : x D = d) :
    Exists fun y => Runs prog (lcN t u) o x (bsel (lc t u d).1 (o + 7) (o + fl)) y /\
      y D = (lc t u d).2.2.2 /\
      (forall i, Nat.beq i T = false -> Nat.beq i U = false -> Nat.beq i D = false -> y i = x i) := by
  have r := lchk_run prog o T U D fl hl hTU hTD hUD t u x ht hu
  rw [hd] at r
  refine Exists.intro _ (And.intro r (And.intro (upd_same _ D _) ?_))
  intro i h1 h2 h3
  show upd (upd (upd x T _) U _) D _ i = x i
  rw [upd_other _ D i _ h3, upd_other _ U i _ h2, upd_other _ T i _ h1]

/-! ## the high registers (the block of F) -/

def Hi (y : Nat -> List Bool) (w : List Bool) : Prop := forall i, y (i + 32) = inpR w i

theorem lt32 (a : Nat) (h : Nat.ble (a + 1) 32 = true) : a < 32 := Nat.le_of_ble_eq_true h

theorem hi_lt (A i : Nat) (hA : A < 32) : Nat.beq (i + 32) A = false :=
  Found.Pnp56.beq_gt (i + 32) A (Nat.lt_of_lt_of_le hA (Nat.le_add_left 32 i))

theorem inpR_nil (i : Nat) : inpR [] i = [] := by
  show Found.Pnp20.selR (Nat.beq i 13) [] [] = []
  cases Nat.beq i 13 with
  | false => rfl
  | true => rfl

theorem hi_init (a : List Bool) : Hi (inpR a) [] := by
  intro i
  rw [inpR_nil, inpR_other a (i + 32) (hi_lt 13 i (lt32 13 rfl))]

theorem hi_keep (x y : Nat -> List Bool) (w : List Bool) (A B : Nat) (hA : A < 32) (hB : B < 32)
    (fr : forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i) (h : Hi x w) : Hi y w :=
  fun i => (fr (i + 32) (hi_lt A i hA) (hi_lt B i hB)).trans (h i)

theorem hi_set (x y : Nat -> List Bool) (w d : List Bool)
    (fr : forall i, Nat.beq i 13 = false -> y (i + 32) = x (i + 32)) (hd : y 45 = d) (h : Hi x w) : Hi y d := by
  intro i
  cases e : Nat.beq i 13 with
  | true =>
    have e' := Found.Pnp2.beq_eq i 13 e
    rw [e', inpR_13]
    exact hd
  | false =>
    rw [fr i e, h i, inpR_other w i e, inpR_other d i e]

theorem e45 (i : Nat) (e : Nat.beq i 13 = false) : Nat.beq (i + 32) 45 = false :=
  (Found.Pnp56.beq_add_r i 13 32).trans e

/-! ## arithmetic for the bound -/

def Bn (n : Nat) : Nat := n + n + n + n + 4

theorem q4 (m n : Nat) (h : m <= n) : m + m + m + m + 4 <= Bn n :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h h) h) h) 4

theorem bA (m n : Nat) (h : m <= n) : m + m + 2 <= Bn n :=
  Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right (m + m) m) (Nat.le_add_right (m + m + m) m))
    (Nat.le_add_left 2 2)) (q4 m n h)

theorem three (m : Nat) : 3 * m = m + m + m := by
  rw [Nat.mul_comm]
  show 0 + m + m + m = m + m + m
  rw [Nat.zero_add]

theorem four (m : Nat) : 4 * m = m + m + m + m := by
  rw [Nat.mul_comm]
  show 0 + m + m + m + m = m + m + m + m
  rw [Nat.zero_add]

theorem bB (m n : Nat) (h : m <= n) : 3 * m + 1 <= Bn n := by
  rw [three]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_add_right (m + m + m) m) (Nat.le_add_left 1 3)) (q4 m n h)

theorem bC (m n : Nat) (h : m <= n) : 4 * m + 1 <= Bn n := by
  rw [four]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 3) _) (q4 m n h)

theorem bD (m n : Nat) (h : m <= n) : m + m + 4 <= Bn n :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right (m + m) m) (Nat.le_add_right (m + m + m) m)) 4)
    (q4 m n h)

theorem bE (n : Nat) : 1 <= Bn n := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 _)

theorem acc (x y k B C : Nat) (h1 : x <= k * B + C) (h2 : y <= B) : x + y <= (k + 1) * B + C := by
  rw [Nat.succ_mul, Nat.add_right_comm]
  exact Nat.add_le_add h1 h2

theorem acc1 (y B : Nat) (h : y <= B) : y <= 1 * B + 0 := by
  rw [Nat.one_mul]; exact h

/-! ## lengths -/

theorem revApp_len : forall (l m : List Bool), (revApp l m).length = l.length + m.length
  | [], m => (Nat.zero_add m.length).symm
  | b :: l, m => by
    show (revApp l (b :: m)).length = l.length + 1 + m.length
    rw [revApp_len l (b :: m), Nat.add_right_comm]
    rfl

theorem unG_len : forall (S acc : List Bool), (unG S acc).1.length + (unG S acc).2.length <= S.length + acc.length
  | [], acc => Nat.le_of_eq (Nat.add_comm acc.length 0)
  | false :: [], acc => Nat.le_trans (Nat.le_of_eq (Nat.add_comm acc.length 0)) (Nat.add_le_add_right (Nat.zero_le 1) _)
  | false :: b :: r, acc => by
    have h := unG_len r (b :: acc)
    refine Nat.le_trans h ?_
    show r.length + (acc.length + 1) <= r.length + 1 + 1 + acc.length
    rw [Nat.add_comm acc.length 1, ← Nat.add_assoc, Nat.add_right_comm r.length 1 1, Nat.add_assoc (r.length + 1) 1 acc.length]
    exact Nat.add_le_add_left (Nat.le_add_left acc.length 1) (r.length + 1)
  | true :: [], acc => Nat.le_trans (Nat.le_of_eq (Nat.add_comm acc.length 0)) (Nat.add_le_add_right (Nat.zero_le 1) _)
  | true :: _ :: r, acc => by
    show acc.length + r.length <= r.length + 1 + 1 + acc.length
    rw [Nat.add_comm acc.length r.length]
    exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right r.length 1) (Nat.le_add_right _ 1)) _

theorem lc_okD : forall (t u d : List Bool), (lc t u d).1 = true -> (lc t u d).2.2.2 = revApp t d
  | [], _, _, _ => rfl
  | _ :: _, [], _, h => Bool.noConfusion h
  | b :: t, _ :: u, d, h => lc_okD t u (b :: d) h

theorem le_l (a b c : Nat) (h : a + b <= c) : a <= c := Nat.le_trans (Nat.le_add_right a b) h
theorem le_r (a b c : Nat) (h : a + b <= c) : b <= c := Nat.le_trans (Nat.le_add_left b a) h

/-! ## the run -/

def vE (eF : PE) : PE :=
  .add (.mul (.c 10) (.add (.add (.add (.add .x .x) .x) .x) (.c 4))) eF

theorem v_run (F : List Ins) (eF : PE) (f : List Bool -> List Bool) (hF : CompRM F eF f) (a : List Bool) :
    Exists fun N => Exists fun y => N <= pe (vE eF) a.length /\ Runs (vP F) N 0 (inpR a) (vP F).length y /\
      outBit (y 16) = vF f a := by
  have hf0 := frag_self (vP F)
  have g1 := fragHT (vP F) 0 (unencP 13 17) (t2 F) hf0
  have g2 := fragHT (vP F) 7 (move 17 18) (t3 F) g1.2
  have g3 := fragHT (vP F) 12 (unencP 18 19) (t4 F) g2.2
  have g4 := fragHT (vP F) 19 (unencP 18 20) (t5 F) g3.2
  have g5 := fragHT (vP F) 26 (move 13 21) (t6 F) g4.2
  have g6 := fragHT (vP F) 31 (lchkP 21 18 45 (25 + F.length)) (t7 F) g5.2
  have g7 := fragHT (vP F) 38 (move 20 45) (t8 F) g6.2
  have g8 := fragHT (vP F) 43 (relocP 32 F) t9 g7.2
  have g8' : Frag (vP F) (43 + F.length) t9 := by
    have e := g8.2
    rw [relocP_len] at e
    exact e
  have g9 := fragHT (vP F) (43 + F.length) (move 19 22) t10 g8'
  have g10 := fragHT (vP F) (43 + F.length + 5) (eqP 22 48 16) t11 g9.2
  have g11 := fragHT (vP F) (43 + F.length + 5 + 7) [.jmp 2] [.push 16 false] g10.2
  have hlen := vP_len F
  -- A: UNENC 13 -> 17
  cases unenc_spec (vP F) 0 13 17 (unAt_of_frag _ _ _ _ g1.1) rfl a [] (inpR a) (inpR_13 a) rfl with
  | intro yA hA =>
  -- B: MOVE 17 -> 18
  cases move_spec (vP F) 7 17 18 g2.1 rfl (unG a []).1 [] yA hA.2.2.1 (hA.2.2.2 18 rfl rfl) with
  | intro yB hB =>
  -- C: UNENC 18 -> 19
  cases unenc_spec (vP F) 12 18 19 (unAt_of_frag _ _ _ _ g3.1) rfl (revApp (unG a []).1 []) [] yB hB.2.2.1
    ((hB.2.2.2 19 rfl rfl).trans (hA.2.2.2 19 rfl rfl)) with
  | intro yC hC =>
  -- D: UNENC 18 -> 20
  cases unenc_spec (vP F) 19 18 20 (unAt_of_frag _ _ _ _ g4.1) rfl (unG (revApp (unG a []).1 []) []).2 [] yC hC.2.1
    ((hC.2.2.2 20 rfl rfl).trans ((hB.2.2.2 20 rfl rfl).trans (hA.2.2.2 20 rfl rfl))) with
  | intro yD hD =>
  -- E: MOVE 13 -> 21
  cases move_spec (vP F) 26 13 21 g5.1 rfl (unG a []).2 [] yD
    ((hD.2.2.2 13 rfl rfl).trans ((hC.2.2.2 13 rfl rfl).trans ((hB.2.2.2 13 rfl rfl).trans hA.2.1)))
    ((hD.2.2.2 21 rfl rfl).trans ((hC.2.2.2 21 rfl rfl).trans ((hB.2.2.2 21 rfl rfl).trans (hA.2.2.2 21 rfl rfl)))) with
  | intro yE hE =>
  -- F': LCHK 21 18 45
  cases lchk_spec (vP F) 31 21 18 45 (25 + F.length) (lcAt_of_frag _ _ _ _ _ _ g6.1) rfl rfl rfl
    (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 [] yE
    (hE.2.2.1)
    ((hE.2.2.2 18 rfl rfl).trans hD.2.1)
    ((hE.2.2.2 45 rfl rfl).trans ((hD.2.2.2 45 rfl rfl).trans ((hC.2.2.2 45 rfl rfl).trans
      ((hB.2.2.2 45 rfl rfl).trans (hA.2.2.2 45 rfl rfl))))) with
  | intro yL hL =>
  -- the lengths
  have l1 := unG_len a []
  have l2 := unG_len (revApp (unG a []).1 []) []
  have l3 := unG_len (unG (revApp (unG a []).1 []) []).2 []
  have ly : (revApp (unG a []).1 []).length = (unG a []).1.length := revApp_len _ []
  have lt : (revApp (unG a []).2 []).length = (unG a []).2.length := revApp_len _ []
  have m1 : (unG a []).1.length <= a.length := le_l _ _ _ l1
  have m2 : (unG a []).2.length <= a.length := le_r _ _ _ l1
  have myv : (revApp (unG a []).1 []).length <= a.length := by rw [ly]; exact m1
  have m3 : (unG (revApp (unG a []).1 []) []).2.length <= a.length := Nat.le_trans (le_r _ _ _ l2) myv
  have m4 : (unG (revApp (unG a []).1 []) []).1.length <= a.length := Nat.le_trans (le_l _ _ _ l2) myv
  have m5 : (unG (unG (revApp (unG a []).1 []) []).2 []).1.length <= a.length := Nat.le_trans (le_l _ _ _ l3) m3
  have mt : (revApp (unG a []).2 []).length <= a.length := by rw [lt]; exact m2
  -- the steps before the check
  have p5 : unN a + (3 * (unG a []).1.length + 1) + unN (revApp (unG a []).1 []) +
      unN (unG (revApp (unG a []).1 []) []).2 + (3 * (unG a []).2.length + 1) +
      lcN (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 <= 6 * Bn a.length + 0 :=
    acc _ _ 5 _ 0 (acc _ _ 4 _ 0 (acc _ _ 3 _ 0 (acc _ _ 2 _ 0 (acc _ _ 1 _ 0
      (acc1 _ _ (Nat.le_trans (unN_le a) (bA a.length a.length (Nat.le_refl _))))
      (bB _ _ m1))
      (Nat.le_trans (unN_le _) (bA _ _ myv)))
      (Nat.le_trans (unN_le _) (bA _ _ m3)))
      (bB _ _ m2))
      (Nat.le_trans (lcN_le _ _) (bC _ _ mt))
  have s5 := runs_seq (vP F) _ _ 0 26 31 (inpR a) yD yE
    (runs_seq (vP F) _ _ 0 19 26 (inpR a) yC yD
      (runs_seq (vP F) _ _ 0 12 19 (inpR a) yB yC
        (runs_seq (vP F) _ _ 0 7 12 (inpR a) yA yB hA.1 hB.1) hC.1) hD.1) hE.1
  have hlr := hL.1
  -- the bit of the check
  cases hok : (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).1 with
  | false =>
    rw [hok] at hlr
    have hlr' : Runs (vP F) (lcN (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2) 31 yE (43 + F.length + 5 + 7 + 1) yL := by
      rw [(ar1 F.length).symm]; exact hlr
    have sp := run1_push (vP F) (43 + F.length + 5 + 7 + 1) 16 false (g11.2 0 _ rfl) yL
    have s := runs_seq (vP F) _ 1 0 _ (43 + F.length + 5 + 7 + 2) (inpR a) yL _
      (runs_seq (vP F) _ _ 0 31 _ (inpR a) yE yL s5 hlr') sp
    rw [hlen.symm] at s
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s ?_)))
    · refine Nat.le_trans (acc _ _ 6 _ 0 p5 (bE a.length)) ?_
      show 7 * Bn a.length + 0 <= 10 * Bn a.length + pe eF a.length
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left 7 3)) (Nat.le_add_right _ _)
    · show outBit (upd yL 16 (false :: yL 16) 16) = vF f a
      rw [upd_same]
      show false = selB _ _ false
      rw [hok]
      rfl
  | true =>
    rw [hok] at hlr
    have hd := lc_okD _ _ _ hok
    -- G: MOVE 20 -> 45
    cases move_spec (vP F) 38 20 45 g7.1 rfl (unG (unG (revApp (unG a []).1 []) []).2 []).1
      (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).2.2.2 yL
      ((hL.2.2 20 rfl rfl rfl).trans ((hE.2.2.2 20 rfl rfl).trans hD.2.2.1)) hL.2.1 with
    | intro yG hG =>
    -- the high block
    have hiE : Hi yE [] :=
      hi_keep yD yE [] 13 21 (lt32 13 rfl) (lt32 21 rfl) hE.2.2.2
        (hi_keep yC yD [] 18 20 (lt32 18 rfl) (lt32 20 rfl) hD.2.2.2
          (hi_keep yB yC [] 18 19 (lt32 18 rfl) (lt32 19 rfl) hC.2.2.2
            (hi_keep yA yB [] 17 18 (lt32 17 rfl) (lt32 18 rfl) hB.2.2.2
              (hi_keep (inpR a) yA [] 13 17 (lt32 13 rfl) (lt32 17 rfl) hA.2.2.2 (hi_init a)))))
    have hiL : Hi yL _ :=
      hi_set yE yL [] _ (fun i e => hL.2.2 (i + 32) (hi_lt 21 i (lt32 21 rfl)) (hi_lt 18 i (lt32 18 rfl)) (e45 i e))
        hL.2.1 hiE
    have hiG : Hi yG _ :=
      hi_set yL yG _ _ (fun i e => hG.2.2.2 (i + 32) (hi_lt 20 i (lt32 20 rfl)) (e45 i e)) hG.2.2.1 hiL
    -- H: call F
    cases hF (revApp (unG (unG (revApp (unG a []).1 []) []).2 []).1
      (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).2.2.2) with
    | intro NF hNF =>
    cases hNF with
    | intro yF hyF =>
    cases call_run (vP F) 43 32 F g8.1 NF _ yF yG yG (And.intro hiG (fun _ _ => rfl)) hyF.2.1 hyF.2.2.1 with
    | intro z hz =>
    -- I: MOVE 19 -> 22
    have z19 : z 19 = (unG (revApp (unG a []).1 []) []).1 :=
      (hz.2.2 19 (lt32 19 rfl)).trans ((hG.2.2.2 19 rfl rfl).trans ((hL.2.2 19 rfl rfl rfl).trans
        ((hE.2.2.2 19 rfl rfl).trans ((hD.2.2.2 19 rfl rfl).trans hC.2.2.1))))
    have z22 : z 22 = [] :=
      (hz.2.2 22 (lt32 22 rfl)).trans ((hG.2.2.2 22 rfl rfl).trans ((hL.2.2 22 rfl rfl rfl).trans
        ((hE.2.2.2 22 rfl rfl).trans ((hD.2.2.2 22 rfl rfl).trans ((hC.2.2.2 22 rfl rfl).trans
          ((hB.2.2.2 22 rfl rfl).trans (hA.2.2.2 22 rfl rfl)))))))
    have z16 : z 16 = [] :=
      (hz.2.2 16 (lt32 16 rfl)).trans ((hG.2.2.2 16 rfl rfl).trans ((hL.2.2 16 rfl rfl rfl).trans
        ((hE.2.2.2 16 rfl rfl).trans ((hD.2.2.2 16 rfl rfl).trans ((hC.2.2.2 16 rfl rfl).trans
          ((hB.2.2.2 16 rfl rfl).trans (hA.2.2.2 16 rfl rfl)))))))
    cases move_spec (vP F) (43 + F.length) 19 22 g9.1 rfl _ [] z z19 z22 with
    | intro yI hI =>
    -- J: EQ 22 48 16
    have i48 : yI 48 = f (revApp (unG (unG (revApp (unG a []).1 []) []).2 []).1
        (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).2.2.2) :=
      (hI.2.2.2 48 rfl rfl).trans ((hz.2.1 16).trans hyF.2.2.2)
    cases eq_run (vP F) (43 + F.length + 5) 22 48 16 (eqAt_of_frag _ _ _ _ _ g10.1) rfl rfl rfl _ _ yI hI.2.2.1 i48 with
    | intro Ne hNe =>
    cases hNe with
    | intro yJ hJ =>
    have sj := run1_jmp (vP F) (43 + F.length + 5 + 7) (43 + F.length + 5 + 7 + 2) (g11.1 0 _ rfl) yJ
    have hcall : Runs (vP F) NF 43 yG (43 + F.length) z := hz.1
    have s := runs_seq (vP F) _ 1 0 _ (43 + F.length + 5 + 7 + 2) (inpR a) yJ yJ
      (runs_seq (vP F) _ Ne 0 _ (43 + F.length + 5 + 7) (inpR a) yI yJ
        (runs_seq (vP F) _ _ 0 _ (43 + F.length + 5) (inpR a) z yI
          (runs_seq (vP F) _ NF 0 43 (43 + F.length) (inpR a) yG z
            (runs_seq (vP F) _ _ 0 38 43 (inpR a) yL yG
              (runs_seq (vP F) _ _ 0 31 38 (inpR a) yE yL s5 hlr) hG.1) hcall) hI.1) hJ.2.1) sj
    -- the length of the input of F
    have mw : (revApp (unG (unG (revApp (unG a []).1 []) []).2 []).1
        (lc (revApp (unG a []).2 []) (unG (unG (revApp (unG a []).1 []) []).2 []).2 []).2.2.2).length <= a.length := by
      rw [revApp_len, hd, revApp_len, lt]
      show (unG (unG (revApp (unG a []).1 []) []).2 []).1.length + ((unG a []).2.length + 0) <= a.length
      refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (le_l _ _ _ l3) (Nat.le_trans (le_r _ _ _ l2) (Nat.le_of_eq ly))) _) ?_
      exact l1
    rw [hlen.symm] at s
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s ?_)))
    · refine acc _ _ 9 _ _ (acc _ _ 8 _ _ (acc _ _ 7 _ _ ?_ (bB _ _ m4)) ?_) (bE a.length)
      · exact Nat.add_le_add (acc _ _ 6 _ 0 p5 (bB _ _ m5)) (Nat.le_trans hyF.1 (pe_mono _ _ mw eF))
      · have hr : (revApp (unG (revApp (unG a []).1 []) []).1 []).length <= a.length := by
          rw [revApp_len]; exact m4
        exact Nat.le_trans hJ.1 (bD _ _ hr)
    · rw [hJ.2.2.1, hI.2.2.2 16 rfl rfl, z16]
      show beqL (revApp (unG (revApp (unG a []).1 []) []).1 []) _ = selB _ _ false
      rw [hok]
      rfl

end Found.Pnp74

#print axioms Found.Pnp74.fragHT
#print axioms Found.Pnp74.appI_len
#print axioms Found.Pnp74.mapI_len
#print axioms Found.Pnp74.seqI_len
#print axioms Found.Pnp74.vP_len
#print axioms Found.Pnp74.ar1
#print axioms Found.Pnp74.unenc_spec
#print axioms Found.Pnp74.move_spec
#print axioms Found.Pnp74.lchk_spec
#print axioms Found.Pnp74.lt32
#print axioms Found.Pnp74.hi_lt
#print axioms Found.Pnp74.inpR_nil
#print axioms Found.Pnp74.hi_init
#print axioms Found.Pnp74.hi_keep
#print axioms Found.Pnp74.hi_set
#print axioms Found.Pnp74.e45
#print axioms Found.Pnp74.q4
#print axioms Found.Pnp74.bA
#print axioms Found.Pnp74.three
#print axioms Found.Pnp74.four
#print axioms Found.Pnp74.bB
#print axioms Found.Pnp74.bC
#print axioms Found.Pnp74.bD
#print axioms Found.Pnp74.bE
#print axioms Found.Pnp74.acc
#print axioms Found.Pnp74.acc1
#print axioms Found.Pnp74.revApp_len
#print axioms Found.Pnp74.unG_len
#print axioms Found.Pnp74.lc_okD
#print axioms Found.Pnp74.le_l
#print axioms Found.Pnp74.le_r
#print axioms Found.Pnp74.v_run
