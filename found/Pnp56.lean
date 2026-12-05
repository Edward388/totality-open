/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 56. found/Pnp56 -- the track machine of a register program (CL3c, 14).

  From a register program p (Pnp20), a register count R and a counter width W, a concrete
  track machine mach p R W is built. Tracks: 0 marks the home cell, 1 marks the first
  register cell, register i lies on tracks trA i = i + 2 (present) and trV R i = i + R + 2
  (value). States are two tag bits and the counter in thermometer code thm W pc (fixed width
  W, so every state has W + 2 bits):
    * code pc (tags 0 0): at home and on the way back; any present bit set: stay, go left;
      none set: go right into ist pc;
    * ist pc (tags 1 0): the instruction pc. push r b: run right over present cells, write
      the first absent cell (present, value b), go left in code (pc + 1). pop r e z o: run
      right over present cells; on the first absent cell turn left, into code e if it is
      the first register cell (empty register), into qst pc otherwise. jmp l: turn left into
      code l;
    * qst pc (tags 0 1): pop's second phase: clear the present bit, go left into code o or
      code z by the value bit.
  On a cell with the home mark every write is the identity. Proved: the behaviour of each
  state on symbols, in the forms used by Pnp53 (Fwd, Keep, Turn, the bits written), and
  that writes never change the two mark tracks (marks_kept, home_fixed).
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp55
import found.Pnp54

namespace Found.Pnp56

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins Cfg selR nthI)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45 (Keep)
open Found.Pnp48 (Turn)
open Found.Pnp53 (Fwd bsel)
open Found.Pnp55 (setd nthd_setd_same nthd_setd_other anyT anyT_true anyT_false)

/-! ## Counter code -/

def thm : Nat -> Nat -> List Bool
  | 0, _ => []
  | W + 1, 0 => false :: thm W 0
  | W + 1, n + 1 => true :: thm W n

def cnt : List Bool -> Nat
  | [] => 0
  | false :: _ => 0
  | true :: l => cnt l + 1

theorem cnt_thm : forall W n, n <= W -> cnt (thm W n) = n := by
  intro W
  induction W with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact absurd h (Nat.not_succ_le_zero n)
  | succ W ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ n =>
      show cnt (thm W n) + 1 = n + 1
      rw [ih n (Nat.le_of_succ_le_succ h)]

theorem thm_len : forall W n, (thm W n).length = W := by
  intro W
  induction W with
  | zero => intro n; rfl
  | succ W ih =>
    intro n
    cases n with
    | zero => show (thm W 0).length + 1 = W + 1; rw [ih 0]
    | succ n => show (thm W n).length + 1 = W + 1; rw [ih n]

theorem nthI_lt : forall (p : List Ins) (n : Nat) (i : Ins), nthI p n = some i -> n < p.length := by
  intro p
  induction p with
  | nil =>
    intro n i h
    have h' : (none : Option Ins) = some i := h
    cases h'
  | cons a p ih =>
    intro n i h
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ n => exact Nat.succ_le_succ (ih n i h)

/-! ## Tracks and states -/

def trA (i : Nat) : Nat := i + 2
def trV (R i : Nat) : Nat := i + R + 2

def code (W pc : Nat) : List Bool := false :: false :: thm W pc
def ist (W pc : Nat) : List Bool := true :: false :: thm W pc
def qst (W pc : Nat) : List Bool := false :: true :: thm W pc

def iNext (W : Nat) (c s : List Bool) : Option Ins -> List Bool
  | none => true :: false :: c
  | some (.push rr _) => selR (nthd s (trA rr)) (true :: false :: c) (code W (cnt c + 1))
  | some (.pop rr e _ _) =>
      selR (nthd s (trA rr)) (true :: false :: c) (selR (nthd s 1) (code W e) (false :: true :: c))
  | some (.jmp l) => code W l

def qNext (R W : Nat) (c s : List Bool) : Option Ins -> List Bool
  | none => false :: true :: c
  | some (.push _ _) => false :: true :: c
  | some (.pop rr _ z o) => code W (bsel (nthd s (trV R rr)) o z)
  | some (.jmp _) => false :: true :: c

def nxt (p : List Ins) (R W : Nat) : List Bool -> List Bool -> List Bool
  | [], _ => []
  | [x], _ => [x]
  | false :: false :: c, s => selR (anyT s trA R) (false :: false :: c) (true :: false :: c)
  | true :: false :: c, s => iNext W c s (nthI p (cnt c))
  | false :: true :: c, s => qNext R W c s (nthI p (cnt c))
  | true :: true :: c, _ => true :: true :: c

def iWr (R : Nat) (s : List Bool) : Option Ins -> List Bool
  | none => s
  | some (.push rr b) => selR (nthd s (trA rr)) s (setd (setd s (trA rr) true) (trV R rr) b)
  | some (.pop _ _ _ _) => s
  | some (.jmp _) => s

def qWr (s : List Bool) : Option Ins -> List Bool
  | none => s
  | some (.push _ _) => s
  | some (.pop rr _ _ _) => setd s (trA rr) false
  | some (.jmp _) => s

def wr0 (p : List Ins) (R : Nat) : List Bool -> List Bool -> List Bool
  | [], s => s
  | [_], s => s
  | false :: false :: _, s => s
  | true :: false :: c, s => iWr R s (nthI p (cnt c))
  | false :: true :: c, s => qWr s (nthI p (cnt c))
  | true :: true :: _, s => s

def wrt (p : List Ins) (R : Nat) (q s : List Bool) : List Bool := selR (nthd s 0) s (wr0 p R q s)

def iRt (s : List Bool) : Option Ins -> Bool
  | none => false
  | some (.push rr _) => nthd s (trA rr)
  | some (.pop rr _ _ _) => nthd s (trA rr)
  | some (.jmp _) => false

def rt (p : List Ins) (R : Nat) : List Bool -> List Bool -> Bool
  | [], _ => false
  | [_], _ => false
  | false :: false :: _, s => !(anyT s trA R)
  | true :: false :: c, s => iRt s (nthI p (cnt c))
  | false :: true :: _, _ => false
  | true :: true :: _, _ => false

def mach (p : List Ins) (R W : Nat) : TMk :=
  TMk.mk (W + 2) (R + R + 1) (nxt p R W) (wrt p R) (rt p R)

/-! ## Small facts -/

theorem selR_same (b : Bool) (v : List Bool) : selR b v v = v := by
  cases b with
  | false => rfl
  | true => rfl

theorem beq_add_r (i j : Nat) : forall R, Nat.beq (i + R) (j + R) = Nat.beq i j := by
  intro R
  induction R with
  | zero => rfl
  | succ R ih => exact ih

theorem beq_lt (a b : Nat) (h : a < b) : Nat.beq a b = false :=
  Found.Pnp2.beq_false_of_ne a b (fun e => Nat.not_succ_le_self b (e ▸ h))

theorem beq_gt (a b : Nat) (h : b < a) : Nat.beq a b = false :=
  Found.Pnp2.beq_false_of_ne a b (fun e => Nat.not_succ_le_self a (e.symm ▸ h))

theorem lt_addR (i R : Nat) (rr : Nat) (h : i < R) : i < rr + R :=
  Nat.lt_of_lt_of_le h (Nat.le_add_left R rr)

/-- Tracks of different registers, or present and value tracks, differ. -/
theorem bAV (R i rr : Nat) (hi : i < R) : Nat.beq (trA i) (trV R rr) = false :=
  beq_lt i (rr + R) (lt_addR i R rr hi)

theorem bVA (R i rr : Nat) (hr : rr < R) : Nat.beq (trV R i) (trA rr) = false :=
  beq_gt (i + R) rr (lt_addR rr R i hr)

theorem bAA (i rr : Nat) (h : Nat.beq i rr = false) : Nat.beq (trA i) (trA rr) = false := h

theorem bVV (R i rr : Nat) (h : Nat.beq i rr = false) : Nat.beq (trV R i) (trV R rr) = false := by
  show Nat.beq (i + R) (rr + R) = false
  rw [beq_add_r]
  exact h

theorem trA_lt (R i : Nat) (hi : i < R) : trA i < (mach [] R 0).k + 1 :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_trans hi (Nat.le_add_left R R)))

theorem trV_lt (R i : Nat) (hi : i < R) : trV R i < (mach [] R 0).k + 1 :=
  Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm i R 1)) (Nat.add_le_add_right hi R)))

theorem k_eq (p : List Ins) (R W : Nat) : (mach p R W).k = R + R + 1 := rfl

/-! ## Writes and marks -/

theorem wr0_keep (p : List Ins) (R : Nat) (j : Nat) (hA : forall r, Nat.beq j (trA r) = false)
    (hV : forall r, Nat.beq j (trV R r) = false) :
    forall q s, nthd (wr0 p R q s) j = nthd s j := by
  intro q s
  match q with
  | [] => rfl
  | [_] => rfl
  | false :: false :: _ => rfl
  | true :: true :: _ => rfl
  | true :: false :: c =>
    show nthd (iWr R s (nthI p (cnt c))) j = nthd s j
    cases nthI p (cnt c) with
    | none => rfl
    | some ins =>
      cases ins with
      | push rr b =>
        show nthd (selR (nthd s (trA rr)) s (setd (setd s (trA rr) true) (trV R rr) b)) j = nthd s j
        cases nthd s (trA rr) with
        | true => rfl
        | false =>
          show nthd (setd (setd s (trA rr) true) (trV R rr) b) j = nthd s j
          rw [nthd_setd_other _ _ _ _ (hV rr), nthd_setd_other _ _ _ _ (hA rr)]
      | pop rr e z o => rfl
      | jmp l => rfl
  | false :: true :: c =>
    show nthd (qWr s (nthI p (cnt c))) j = nthd s j
    cases nthI p (cnt c) with
    | none => rfl
    | some ins =>
      cases ins with
      | push rr b => rfl
      | pop rr e z o =>
        show nthd (setd s (trA rr) false) j = nthd s j
        exact nthd_setd_other _ _ _ _ (hA rr)
      | jmp l => rfl

theorem wrt_bit (p : List Ins) (R : Nat) (j : Nat) (hA : forall r, Nat.beq j (trA r) = false)
    (hV : forall r, Nat.beq j (trV R r) = false) (q s : List Bool) :
    nthd (wrt p R q s) j = nthd s j := by
  show nthd (selR (nthd s 0) s (wr0 p R q s)) j = nthd s j
  cases nthd s 0 with
  | true => rfl
  | false => exact wr0_keep p R j hA hV q s

/-- The two mark tracks are never written. -/
theorem marks_kept (p : List Ins) (R W : Nat) (q s : List Bool) :
    nthd ((mach p R W).write q s) 0 = nthd s 0 /\ nthd ((mach p R W).write q s) 1 = nthd s 1 :=
  And.intro (wrt_bit p R 0 (fun _ => rfl) (fun _ => rfl) q s)
    (wrt_bit p R 1 (fun _ => rfl) (fun _ => rfl) q s)

/-- On a home-marked symbol every write is the identity. -/
theorem home_fixed (p : List Ins) (R W : Nat) (q s : List Bool) (h : nthd s 0 = true) :
    (mach p R W).write q s = s := by
  show selR (nthd s 0) s (wr0 p R q s) = s
  rw [h]
  rfl

theorem wrt_id_of (p : List Ins) (R : Nat) (q s : List Bool) (h : wr0 p R q s = s) :
    wrt p R q s = s := by
  show selR (nthd s 0) s (wr0 p R q s) = s
  rw [h]
  exact selR_same _ s

/-! ## The home and return state -/

theorem fwd_code (p : List Ins) (R W pc : Nat) (s : List Bool) (h : anyT s trA R = false) :
    Fwd (mach p R W) (code W pc) (ist W pc) s := by
  refine Fwd.mk ?_ (wrt_id_of p R _ s rfl) ?_
  · show selR (anyT s trA R) (code W pc) (ist W pc) = ist W pc
    rw [h]; rfl
  · show (!(anyT s trA R)) = true
    rw [h]; rfl

theorem keep_code (p : List Ins) (R W pc rr : Nat) (hr : rr < R) (s : List Bool)
    (hs : nthd s (trA rr) = true) : Keep (mach p R W) (code W pc) s false := by
  have ha : anyT s trA R = true := anyT_true s trA rr hs R hr
  refine Keep.mk ?_ (wrt_id_of p R _ s rfl) ?_
  · show selR (anyT s trA R) (code W pc) (ist W pc) = code W pc
    rw [ha]; rfl
  · show (!(anyT s trA R)) = false
    rw [ha]; rfl

/-! ## The instruction state -/

theorem ist_look (p : List Ins) (W pc : Nat) (i : Ins) (hp : p.length <= W) (hi : nthI p pc = some i) :
    nthI p (cnt (thm W pc)) = some i := by
  rw [cnt_thm W pc (Nat.le_trans (Nat.le_of_lt (nthI_lt p pc i hi)) hp)]
  exact hi

theorem keep_ist (p : List Ins) (R W pc rr : Nat) (i : Ins) (hp : p.length <= W)
    (hi : nthI p pc = some i) (hrr : forall s, iRt s (some i) = nthd s (trA rr))
    (hnx : forall s, nthd s (trA rr) = true -> iNext W (thm W pc) s (some i) = ist W pc)
    (hwr : forall s, nthd s (trA rr) = true -> iWr R s (some i) = s)
    (s : List Bool) (hs : nthd s (trA rr) = true) : Keep (mach p R W) (ist W pc) s true := by
  have hl := ist_look p W pc i hp hi
  refine Keep.mk ?_ ?_ ?_
  · show iNext W (thm W pc) s (nthI p (cnt (thm W pc))) = ist W pc
    rw [hl]; exact hnx s hs
  · apply wrt_id_of
    show iWr R s (nthI p (cnt (thm W pc))) = s
    rw [hl]; exact hwr s hs
  · show iRt s (nthI p (cnt (thm W pc))) = true
    rw [hl, hrr s]; exact hs

theorem keep_push (p : List Ins) (R W pc rr : Nat) (b : Bool) (hp : p.length <= W)
    (hi : nthI p pc = some (Ins.push rr b)) (s : List Bool) (hs : nthd s (trA rr) = true) :
    Keep (mach p R W) (ist W pc) s true :=
  keep_ist p R W pc rr _ hp hi (fun _ => rfl)
    (fun s hs => by show selR (nthd s (trA rr)) _ _ = _; rw [hs]; rfl)
    (fun s hs => by show selR (nthd s (trA rr)) _ _ = _; rw [hs]; rfl) s hs

theorem keep_pop (p : List Ins) (R W pc rr e z o : Nat) (hp : p.length <= W)
    (hi : nthI p pc = some (Ins.pop rr e z o)) (s : List Bool) (hs : nthd s (trA rr) = true) :
    Keep (mach p R W) (ist W pc) s true :=
  keep_ist p R W pc rr _ hp hi (fun _ => rfl)
    (fun s hs => by show selR (nthd s (trA rr)) _ _ = _; rw [hs]; rfl)
    (fun _ _ => rfl) s hs

/-- push at the first absent cell (not home): the bits written, the turn, the next state. -/
theorem push_write (p : List Ins) (R W pc rr : Nat) (b : Bool) (hp : p.length <= W) (hR : rr < R)
    (hi : nthI p pc = some (Ins.push rr b)) (s : List Bool) (hs : nthd s (trA rr) = false)
    (h0 : nthd s 0 = false) :
    (mach p R W).write (ist W pc) s = setd (setd s (trA rr) true) (trV R rr) b /\
    (mach p R W).right (ist W pc) s = false /\
    (mach p R W).next (ist W pc) s = code W (pc + 1) /\
    nthd (setd (setd s (trA rr) true) (trV R rr) b) (trA rr) = true /\
    nthd (setd (setd s (trA rr) true) (trV R rr) b) (trV R rr) = b /\
    (forall i, i < R -> Nat.beq i rr = false ->
      nthd (setd (setd s (trA rr) true) (trV R rr) b) (trA i) = nthd s (trA i) /\
      nthd (setd (setd s (trA rr) true) (trV R rr) b) (trV R i) = nthd s (trV R i)) := by
  have hl := ist_look p W pc _ hp hi
  have hpc : pc <= W := Nat.le_trans (Nat.le_of_lt (nthI_lt p pc _ hi)) hp
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · show selR (nthd s 0) s (wr0 p R (ist W pc) s) = _
    rw [h0]
    show iWr R s (nthI p (cnt (thm W pc))) = _
    rw [hl]
    show selR (nthd s (trA rr)) s _ = _
    rw [hs]; rfl
  · show iRt s (nthI p (cnt (thm W pc))) = false
    rw [hl]; exact hs
  · show iNext W (thm W pc) s (nthI p (cnt (thm W pc))) = code W (pc + 1)
    rw [hl]
    show selR (nthd s (trA rr)) _ (code W (cnt (thm W pc) + 1)) = _
    rw [hs, cnt_thm W pc hpc]; rfl
  · rw [nthd_setd_other _ _ _ _ (bAV R rr rr hR)]
    exact nthd_setd_same _ _ _
  · exact nthd_setd_same _ _ _
  · intro i hiR hne
    refine And.intro ?_ ?_
    · rw [nthd_setd_other _ _ _ _ (bAV R i rr hiR), nthd_setd_other _ _ _ _ (bAA i rr hne)]
    · rw [nthd_setd_other _ _ _ _ (bVV R i rr hne), nthd_setd_other _ _ _ _ (bVA R i rr hR)]

/-- pop on the first absent cell: the turn into code e (first cell) or qst pc (later cell). -/
theorem pop_turn_empty (p : List Ins) (R W pc rr e z o : Nat) (hp : p.length <= W)
    (hi : nthI p pc = some (Ins.pop rr e z o)) (s : List Bool) (hs : nthd s (trA rr) = false)
    (hf : nthd s 1 = true) : Turn (mach p R W) (ist W pc) (code W e) s := by
  have hl := ist_look p W pc _ hp hi
  refine Turn.mk ?_ ?_ ?_
  · show iNext W (thm W pc) s (nthI p (cnt (thm W pc))) = code W e
    rw [hl]
    show selR (nthd s (trA rr)) _ (selR (nthd s 1) (code W e) _) = _
    rw [hs, hf]; rfl
  · apply wrt_id_of
    show iWr R s (nthI p (cnt (thm W pc))) = s
    rw [hl]; rfl
  · show iRt s (nthI p (cnt (thm W pc))) = false
    rw [hl]; exact hs

theorem pop_turn_cons (p : List Ins) (R W pc rr e z o : Nat) (hp : p.length <= W)
    (hi : nthI p pc = some (Ins.pop rr e z o)) (s : List Bool) (hs : nthd s (trA rr) = false)
    (hf : nthd s 1 = false) : Turn (mach p R W) (ist W pc) (qst W pc) s := by
  have hl := ist_look p W pc _ hp hi
  refine Turn.mk ?_ ?_ ?_
  · show iNext W (thm W pc) s (nthI p (cnt (thm W pc))) = qst W pc
    rw [hl]
    show selR (nthd s (trA rr)) _ (selR (nthd s 1) (code W e) _) = _
    rw [hs, hf]; rfl
  · apply wrt_id_of
    show iWr R s (nthI p (cnt (thm W pc))) = s
    rw [hl]; rfl
  · show iRt s (nthI p (cnt (thm W pc))) = false
    rw [hl]; exact hs

/-- pop's second state on the last present cell (not home). -/
theorem pop_erase (p : List Ins) (R W pc rr e z o : Nat) (hp : p.length <= W) (hR : rr < R)
    (hi : nthI p pc = some (Ins.pop rr e z o)) (s : List Bool) (h0 : nthd s 0 = false) :
    (mach p R W).write (qst W pc) s = setd s (trA rr) false /\
    (mach p R W).right (qst W pc) s = false /\
    (mach p R W).next (qst W pc) s = code W (bsel (nthd s (trV R rr)) o z) /\
    nthd (setd s (trA rr) false) (trA rr) = false /\
    (forall i, i < R -> Nat.beq i rr = false ->
      nthd (setd s (trA rr) false) (trA i) = nthd s (trA i) /\
      nthd (setd s (trA rr) false) (trV R i) = nthd s (trV R i)) := by
  have hl := ist_look p W pc _ hp hi
  refine And.intro ?_ (And.intro rfl (And.intro ?_ (And.intro (nthd_setd_same _ _ _) ?_)))
  · show selR (nthd s 0) s (wr0 p R (qst W pc) s) = _
    rw [h0]
    show qWr s (nthI p (cnt (thm W pc))) = _
    rw [hl]; rfl
  · show qNext R W (thm W pc) s (nthI p (cnt (thm W pc))) = _
    rw [hl]; rfl
  · intro i _ hne
    exact And.intro (nthd_setd_other _ _ _ _ (bAA i rr hne)) (nthd_setd_other _ _ _ _ (bVA R i rr hR))

theorem jmp_turn (p : List Ins) (R W pc l : Nat) (hp : p.length <= W)
    (hi : nthI p pc = some (Ins.jmp l)) (s : List Bool) : Turn (mach p R W) (ist W pc) (code W l) s := by
  have hl := ist_look p W pc _ hp hi
  refine Turn.mk ?_ ?_ ?_
  · show iNext W (thm W pc) s (nthI p (cnt (thm W pc))) = code W l
    rw [hl]; rfl
  · apply wrt_id_of
    show iWr R s (nthI p (cnt (thm W pc))) = s
    rw [hl]; rfl
  · show iRt s (nthI p (cnt (thm W pc))) = false
    rw [hl]; rfl

/-- Every state of the machine has W + 2 bits. -/
theorem code_len (W pc : Nat) : (code W pc).length = W + 2 := by
  show (thm W pc).length + 1 + 1 = W + 2
  rw [thm_len]

end Found.Pnp56

#print axioms Found.Pnp56.cnt_thm
#print axioms Found.Pnp56.thm_len
#print axioms Found.Pnp56.nthI_lt
#print axioms Found.Pnp56.selR_same
#print axioms Found.Pnp56.beq_add_r
#print axioms Found.Pnp56.beq_lt
#print axioms Found.Pnp56.beq_gt
#print axioms Found.Pnp56.bAV
#print axioms Found.Pnp56.bVA
#print axioms Found.Pnp56.bVV
#print axioms Found.Pnp56.trA_lt
#print axioms Found.Pnp56.trV_lt
#print axioms Found.Pnp56.wr0_keep
#print axioms Found.Pnp56.wrt_bit
#print axioms Found.Pnp56.marks_kept
#print axioms Found.Pnp56.home_fixed
#print axioms Found.Pnp56.fwd_code
#print axioms Found.Pnp56.keep_code
#print axioms Found.Pnp56.keep_push
#print axioms Found.Pnp56.keep_pop
#print axioms Found.Pnp56.push_write
#print axioms Found.Pnp56.pop_turn_empty
#print axioms Found.Pnp56.pop_turn_cons
#print axioms Found.Pnp56.pop_erase
#print axioms Found.Pnp56.jmp_turn
#print axioms Found.Pnp56.code_len
