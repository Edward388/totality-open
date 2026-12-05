/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 43. found/Pnp43 -- a multi-track Turing machine as a local machine (CL3c, 1).

  CL3c simulates the register machine (Pnp20) by a Turing machine. Registers are easiest
  on separate tracks, so the one-bit tape of Pnp12 is widened: a tape cell holds k + 1
  bits (tracks 0..k), states are bit lists of length m, and from state q reading the
  symbol s (the k + 1 bits of the head cell) the machine moves to next q s, writes
  write q s and moves right iff right q s. A configuration is laid out on cells of
  K = m + 2 + k bits in the shape of Pnp12, so that the pins and the reduction program of
  Pnp14-Pnp42 apply unchanged: bit 0 track 0, bit 1 "the head is here", bits 2..m + 1 the
  state where the head is (false elsewhere), bits m + 2 + i track i + 1. (k = 0 is the
  machine of Pnp12.) Proved: one step of the width-W local machine (Pnp10) with the rule
  below, on the layout of a configuration, is the layout of the next configuration at
  every cell j <= W and bit b < K, when the head is at a cell p + 1 with p + 2 < W, the
  boundary cell W holds false and the state has m bits.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp12

namespace Found.Pnp43

open Found.Pnp1 (read)
open Found.Pnp7 (nthd read_nthd length_read)
open Found.Pnp9 (leftIdx)
open Found.Pnp10 (Conf nbC stepW gate read_ext_k beq_refl)
open Found.Pnp12 (sel selN accL accC accR head_eq head_eq2 beqW and_assoc3)

structure TMk where
  m : Nat
  k : Nat
  next : List Bool -> List Bool -> List Bool
  write : List Bool -> List Bool -> List Bool
  right : List Bool -> List Bool -> Bool

/-- Tapes: cell j, bit i. -/
abbrev Tape := Nat -> Nat -> Bool

/-- pick m i f g: f i for i < m, g (i - m) otherwise (structural in m). -/
def pick : Nat -> Nat -> (Nat -> Bool) -> (Nat -> Bool) -> Bool
  | 0, i, _, g => g i
  | _ + 1, 0, f, _ => f 0
  | m + 1, i + 1, f, g => pick m i (fun j => f (j + 1)) g

theorem pick_lo : forall m i (f g : Nat -> Bool), i < m -> pick m i f g = f i := by
  intro m
  induction m with
  | zero => intro i f g h; exact False.elim (Nat.not_lt_zero i h)
  | succ m ih =>
    intro i f g h
    cases i with
    | zero => rfl
    | succ i => exact ih i (fun j => f (j + 1)) g (Nat.lt_of_succ_lt_succ h)

theorem pick_hi : forall m i (f g : Nat -> Bool), pick m (m + i) f g = g i := by
  intro m
  induction m with
  | zero => intro i f g; show g (0 + i) = g i; rw [Nat.zero_add]
  | succ m ih =>
    intro i f g
    show pick (m + 1) (m + 1 + i) f g = g i
    rw [Nat.add_right_comm m 1 i]
    exact ih i (fun j => f (j + 1)) g

theorem pick_congr : forall m n i (f g f' g' : Nat -> Bool),
    (forall i, i < m -> f i = f' i) -> (forall i, i < n -> g i = g' i) -> i < m + n ->
    pick m i f g = pick m i f' g' := by
  intro m
  induction m with
  | zero =>
    intro n i f g f' g' _ hg hi
    exact hg i ((congrArg (fun t => i < t) (Nat.zero_add n)).mp hi)
  | succ m ih =>
    intro n i f g f' g' hf hg hi
    cases i with
    | zero => exact hf 0 (Nat.zero_lt_succ m)
    | succ i =>
      have hi' : i + 1 < m + n + 1 := (congrArg (fun t => i + 1 < t) (Nat.add_right_comm m 1 n)).mp hi
      exact ih n i (fun j => f (j + 1)) g (fun j => f' (j + 1)) g'
        (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)) hg (Nat.lt_of_succ_lt_succ hi')

theorem pick_ff : forall m i, pick m i (fun _ => false) (fun _ => false) = false := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

variable (M : TMk)

/-- Cells have K = m + 2 + k bits; symbols have k + 1 tracks. -/
def K : Nat := M.m + 2 + M.k

/-! ## Layout -/

def cellK (h : Bool) (q : List Bool) (s : Nat -> Bool) : Nat -> Bool
  | 0 => s 0
  | 1 => h
  | i + 2 => pick M.m i (fun i => h && nthd q i) (fun i => s (i + 1))

def encK (tape : Tape) (pos : Nat) (q : List Bool) : Conf :=
  fun j b => cellK M (Nat.beq j pos) q (tape j) b

/-! ## The local rule -/

/-- Track i of a cell: bit 0, or bit m + 2 + (i - 1). -/
def trk (g : Nat -> Bool) : Nat -> Bool
  | 0 => g 0
  | i + 1 => g (M.m + 2 + i)

def stG (g : Nat -> Bool) : List Bool := read (fun i => g (i + 2)) 0 M.m
def syG (g : Nat -> Bool) : List Bool := read (trk M g) 0 (M.k + 1)
def lb (L : List Bool) (i : Nat) : Bool := nthd L i
def cb (L : List Bool) (i : Nat) : Bool := nthd L (K M + i)
def rb (L : List Bool) (i : Nat) : Bool := nthd L (K M + (K M + i))

def Rl (L : List Bool) : Bool := lb L 1 && M.right (stG M (lb L)) (syG M (lb L))
def Rr (L : List Bool) : Bool := rb M L 1 && !(M.right (stG M (rb M L)) (syG M (rb M L)))

def wr (L : List Bool) (i : Nat) : Bool :=
  sel (cb M L 1) (nthd (M.write (stG M (cb M L)) (syG M (cb M L))) i) (trk M (cb M L) i)

def rule (L : List Bool) : Nat -> Bool
  | 0 => wr M L 0
  | 1 => Rl M L || Rr M L
  | i + 2 => pick M.m i
      (fun i => (Rl M L && nthd (M.next (stG M (lb L)) (syG M (lb L))) i) ||
                (Rr M L && nthd (M.next (stG M (rb M L)) (syG M (rb M L))) i))
      (fun i => wr M L (i + 1))

/-! ## The Turing step -/

def symAt (tape : Tape) (pos : Nat) : List Bool := read (tape pos) 0 (M.k + 1)

def tapeN (tape : Tape) (pos : Nat) (q : List Bool) : Tape :=
  fun j i => sel (Nat.beq j pos) (nthd (M.write q (symAt M tape pos)) i) (tape j i)

def posN (tape : Tape) (pos : Nat) (q : List Bool) : Nat :=
  selN (M.right q (symAt M tape pos)) (pos + 1) (pos - 1)

def qN (tape : Tape) (pos : Nat) (q : List Bool) : List Bool := M.next q (symAt M tape pos)

/-! ## Reading the layout -/

theorem trkE (tape : Tape) (pos : Nat) (q : List Bool) (x : Nat) : forall i,
    trk M (encK M tape pos q x) i = tape x i
  | 0 => rfl
  | i + 1 => by
    show cellK M (Nat.beq x pos) q (tape x) (M.m + 2 + i) = tape x (i + 1)
    rw [Nat.add_right_comm M.m 2 i]
    exact pick_hi M.m i _ _

theorem syE (tape : Tape) (pos : Nat) (q : List Bool) (x : Nat) :
    syG M (encK M tape pos q x) = symAt M tape x :=
  read_ext_k _ _ (M.k + 1) (fun i _ => trkE M tape pos q x i)

theorem stE (tape : Tape) (pos : Nat) (q : List Bool) (hq : q.length = M.m) (x : Nat)
    (h : Nat.beq x pos = true) : stG M (encK M tape pos q x) = q := by
  have e : read (fun i => encK M tape pos q x (i + 2)) 0 M.m = read (nthd q) 0 M.m :=
    read_ext_k _ _ M.m (fun i hi => by
      show pick M.m i (fun i => Nat.beq x pos && nthd q i) (fun i => tape x (i + 1)) = nthd q i
      rw [pick_lo M.m i _ _ hi, h]; rfl)
  show read (fun i => encK M tape pos q x (i + 2)) 0 M.m = q
  rw [e, ← hq]
  exact read_nthd q

/-- The head substitution: where the head is, the cell's state and symbol are q and the
head symbol. -/
theorem stq (tape : Tape) (pos : Nat) (q : List Bool) (hq : q.length = M.m)
    (f : List Bool -> List Bool -> Bool) (x : Nat) :
    (Nat.beq x pos && f (stG M (encK M tape pos q x)) (syG M (encK M tape pos q x))) =
    (Nat.beq x pos && f q (symAt M tape pos)) := by
  cases h : Nat.beq x pos with
  | false => rfl
  | true =>
    have e : x = pos := Found.Pnp2.beq_eq x pos h
    rw [stE M tape pos q hq x h, syE, e]

theorem selq (tape : Tape) (pos : Nat) (q : List Bool) (hq : q.length = M.m)
    (f : List Bool -> List Bool -> Bool) (x : Nat) (y : Bool) :
    sel (Nat.beq x pos) (f (stG M (encK M tape pos q x)) (syG M (encK M tape pos q x))) y =
    sel (Nat.beq x pos) (f q (symAt M tape pos)) y := by
  cases h : Nat.beq x pos with
  | false => rfl
  | true =>
    have e : x = pos := Found.Pnp2.beq_eq x pos h
    rw [stE M tape pos q hq x h, syE, e]

/-! ## Accessors on the neighbourhood -/

def nbE (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) : List Bool :=
  nbC (encK M tape pos q) (K M) W j

theorem ltS (i : Nat) (h : i < M.m) : i + 2 < K M :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 2) (Nat.le_add_right _ _)

/-- The bit index of track i. -/
def trkIdx : Nat -> Nat
  | 0 => 0
  | i + 1 => M.m + 2 + i

theorem ltT : forall i, i < M.k + 1 -> trkIdx M i < K M
  | 0, _ => Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)
  | _ + 1, h => Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ h) _

theorem lt1 : 1 < K M :=
  Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ M.m)) (Nat.le_add_right _ _)

theorem trk_acc (g h : Nat -> Bool) (hg : forall b, b < K M -> g b = h b) : forall i, i < M.k + 1 ->
    trk M g i = trk M h i
  | i, hi => by
    have e := hg (trkIdx M i) (ltT M i hi)
    cases i with
    | zero => exact e
    | succ i => exact e

theorem stL (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (lb (nbE M tape pos q W j)) = stG M (encK M tape pos q (leftIdx W j)) :=
  read_ext_k _ _ M.m (fun i hi => accL (encK M tape pos q) (K M) W j (i + 2) (ltS M i hi))

theorem syL (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    syG M (lb (nbE M tape pos q W j)) = syG M (encK M tape pos q (leftIdx W j)) :=
  read_ext_k _ _ (M.k + 1) (trk_acc M _ _ (fun b hb => accL (encK M tape pos q) (K M) W j b hb))

theorem stC (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (cb M (nbE M tape pos q W j)) = stG M (encK M tape pos q j) :=
  read_ext_k _ _ M.m (fun i hi => accC (encK M tape pos q) (K M) W j (i + 2) (ltS M i hi))

theorem syC (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    syG M (cb M (nbE M tape pos q W j)) = syG M (encK M tape pos q j) :=
  read_ext_k _ _ (M.k + 1) (trk_acc M _ _ (fun b hb => accC (encK M tape pos q) (K M) W j b hb))

theorem stR (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (rb M (nbE M tape pos q W j)) = stG M (encK M tape pos q (j + 1)) :=
  read_ext_k _ _ M.m (fun i hi => accR (encK M tape pos q) (K M) W j (i + 2) (ltS M i hi))

theorem syR (tape : Tape) (pos : Nat) (q : List Bool) (W j : Nat) :
    syG M (rb M (nbE M tape pos q W j)) = syG M (encK M tape pos q (j + 1)) :=
  read_ext_k _ _ (M.k + 1) (trk_acc M _ _ (fun b hb => accR (encK M tape pos q) (K M) W j b hb))

/-- The two movement signals of the rule, on a layout. -/
theorem rl_eq (tape : Tape) (p : Nat) (q : List Bool) (hq : q.length = M.m) (W j : Nat)
    (f : List Bool -> List Bool -> Bool) :
    (lb (nbE M tape (p + 1) q W j) 1 && f (stG M (lb (nbE M tape (p + 1) q W j))) (syG M (lb (nbE M tape (p + 1) q W j)))) =
    (Nat.beq (leftIdx W j) (p + 1) && f q (symAt M tape (p + 1))) := by
  have l0 : lb (nbE M tape (p + 1) q W j) 1 = Nat.beq (leftIdx W j) (p + 1) :=
    accL (encK M tape (p + 1) q) (K M) W j 1 (lt1 M)
  rw [l0, stL, syL]
  exact stq M tape (p + 1) q hq f (leftIdx W j)

theorem rr_eq (tape : Tape) (p : Nat) (q : List Bool) (hq : q.length = M.m) (W j : Nat)
    (f : List Bool -> List Bool -> Bool) :
    (rb M (nbE M tape (p + 1) q W j) 1 && f (stG M (rb M (nbE M tape (p + 1) q W j))) (syG M (rb M (nbE M tape (p + 1) q W j)))) =
    (Nat.beq (j + 1) (p + 1) && f q (symAt M tape (p + 1))) := by
  have r0 : rb M (nbE M tape (p + 1) q W j) 1 = Nat.beq (j + 1) (p + 1) :=
    accR (encK M tape (p + 1) q) (K M) W j 1 (lt1 M)
  rw [r0, stR, syR]
  exact stq M tape (p + 1) q hq f (j + 1)

/-- The written track i at cell j. -/
theorem wr_eq (tape : Tape) (p : Nat) (q : List Bool) (hq : q.length = M.m) (W j : Nat) (i : Nat)
    (hi : i < M.k + 1) :
    wr M (nbE M tape (p + 1) q W j) i = sel (Nat.beq j (p + 1)) (nthd (M.write q (symAt M tape (p + 1))) i) (tape j i) := by
  have c1 : cb M (nbE M tape (p + 1) q W j) 1 = Nat.beq j (p + 1) :=
    accC (encK M tape (p + 1) q) (K M) W j 1 (lt1 M)
  have cy : trk M (cb M (nbE M tape (p + 1) q W j)) i = tape j i :=
    (trk_acc M _ _ (fun b hb => accC (encK M tape (p + 1) q) (K M) W j b hb) i hi).trans (trkE M tape (p + 1) q j i)
  show sel (cb M (nbE M tape (p + 1) q W j) 1)
      (nthd (M.write (stG M (cb M (nbE M tape (p + 1) q W j))) (syG M (cb M (nbE M tape (p + 1) q W j)))) i)
      (trk M (cb M (nbE M tape (p + 1) q W j)) i) = _
  rw [c1, cy, stC, syC]
  exact selq M tape (p + 1) q hq (fun a s => nthd (M.write a s) i) j (tape j i)

/-! ## One step -/

theorem step_inside (tape : Tape) (p : Nat) (q : List Bool) (hq : q.length = M.m)
    (W : Nat) (hW : p + 2 < W) (j : Nat) (hj : j < W) (b : Nat) (hb : b < K M) :
    stepW (rule M) (K M) W (encK M tape (p + 1) q) j b =
    encK M (tapeN M tape (p + 1) q) (posN M tape (p + 1) q) (qN M tape (p + 1) q) j b := by
  have hW1 : p + 1 < W := Nat.lt_of_succ_lt hW
  show gate (Nat.beq j W) (rule M (nbE M tape (p + 1) q W j) b) = _
  rw [Found.Pnp2.beq_false_of_ne j W (Nat.ne_of_lt hj)]
  match b, hb with
  | 0, _ => exact wr_eq M tape p q hq W j 0 (Nat.zero_lt_succ _)
  | 1, _ =>
    show ((lb (nbE M tape (p + 1) q W j) 1 && M.right (stG M (lb (nbE M tape (p + 1) q W j))) (syG M (lb (nbE M tape (p + 1) q W j)))) ||
          (rb M (nbE M tape (p + 1) q W j) 1 && (fun a s => !(M.right a s)) (stG M (rb M (nbE M tape (p + 1) q W j))) (syG M (rb M (nbE M tape (p + 1) q W j))))) =
        Nat.beq j (selN (M.right q (symAt M tape (p + 1))) (p + 1 + 1) (p + 1 - 1))
    rw [rl_eq M tape p q hq W j M.right, rr_eq M tape p q hq W j (fun a s => !(M.right a s))]
    exact head_eq W p j hW1 _
  | i + 2, hb' =>
    have hi : i < M.m + M.k :=
      Nat.lt_of_add_lt_add_right ((congrArg (fun t => i + 2 < t) (Nat.add_right_comm M.m 2 M.k)).mp hb')
    show pick M.m i _ _ = pick M.m i _ _
    apply pick_congr M.m M.k i _ _ _ _ _ _ hi
    · intro i _
      show (((lb (nbE M tape (p + 1) q W j) 1 && M.right (stG M (lb (nbE M tape (p + 1) q W j))) (syG M (lb (nbE M tape (p + 1) q W j)))) &&
              nthd (M.next (stG M (lb (nbE M tape (p + 1) q W j))) (syG M (lb (nbE M tape (p + 1) q W j)))) i) ||
            ((rb M (nbE M tape (p + 1) q W j) 1 && !(M.right (stG M (rb M (nbE M tape (p + 1) q W j))) (syG M (rb M (nbE M tape (p + 1) q W j))))) &&
              nthd (M.next (stG M (rb M (nbE M tape (p + 1) q W j))) (syG M (rb M (nbE M tape (p + 1) q W j)))) i)) =
        (Nat.beq j (selN (M.right q (symAt M tape (p + 1))) (p + 1 + 1) (p + 1 - 1)) && nthd (M.next q (symAt M tape (p + 1))) i)
      rw [and_assoc3, and_assoc3]
      rw [rl_eq M tape p q hq W j (fun a s => M.right a s && nthd (M.next a s) i),
          rr_eq M tape p q hq W j (fun a s => !(M.right a s) && nthd (M.next a s) i)]
      exact head_eq2 W p j hW1 _ _
    · intro i hik
      exact wr_eq M tape p q hq W j (i + 1) (Nat.succ_lt_succ hik)

/-- At the boundary cell W the local machine writes false, and so does the layout of the
next configuration when the head stays inside and the tape is false at W. -/
theorem step_boundary (tape : Tape) (p : Nat) (q : List Bool) (W : Nat) (hW : p + 2 < W)
    (htW : forall i, i < M.k + 1 -> tape W i = false) (b : Nat) (hb : b < K M) :
    stepW (rule M) (K M) W (encK M tape (p + 1) q) W b =
    encK M (tapeN M tape (p + 1) q) (posN M tape (p + 1) q) (qN M tape (p + 1) q) W b := by
  have hW1 : p + 1 < W := Nat.lt_of_succ_lt hW
  have hpos : Nat.beq W (posN M tape (p + 1) q) = false := by
    show Nat.beq W (selN (M.right q (symAt M tape (p + 1))) (p + 1 + 1) (p + 1 - 1)) = false
    cases M.right q (symAt M tape (p + 1)) with
    | true => exact Found.Pnp2.beq_false_of_ne W (p + 2) (fun e => Nat.ne_of_lt hW e.symm)
    | false => exact Found.Pnp2.beq_false_of_ne W p (fun e => Nat.ne_of_lt (Nat.lt_of_succ_lt hW1) e.symm)
  have hT : forall i, i < M.k + 1 -> tapeN M tape (p + 1) q W i = false := fun i hi => by
    show sel (Nat.beq W (p + 1)) _ (tape W i) = false
    rw [beqW W p hW1]; exact htW i hi
  show gate (Nat.beq W W) _ = cellK M (Nat.beq W (posN M tape (p + 1) q)) (qN M tape (p + 1) q)
    (tapeN M tape (p + 1) q W) b
  rw [beq_refl W, hpos]
  match b, hb with
  | 0, _ => exact (hT 0 (Nat.zero_lt_succ _)).symm
  | 1, _ => rfl
  | i + 2, hb' =>
    have hi : i < M.m + M.k :=
      Nat.lt_of_add_lt_add_right ((congrArg (fun t => i + 2 < t) (Nat.add_right_comm M.m 2 M.k)).mp hb')
    show false = pick M.m i (fun i => false && nthd (qN M tape (p + 1) q) i) (fun i => tapeN M tape (p + 1) q W (i + 1))
    have e := pick_congr M.m M.k i (fun i => false && nthd (qN M tape (p + 1) q) i)
      (fun i => tapeN M tape (p + 1) q W (i + 1)) (fun _ => false) (fun _ => false) (fun _ _ => rfl)
      (fun i hik => hT (i + 1) (Nat.succ_lt_succ hik)) hi
    rw [e]
    exact (pick_ff M.m i).symm

end Found.Pnp43

#print axioms Found.Pnp43.pick_lo
#print axioms Found.Pnp43.pick_hi
#print axioms Found.Pnp43.pick_congr
#print axioms Found.Pnp43.pick_ff
#print axioms Found.Pnp43.trkE
#print axioms Found.Pnp43.syE
#print axioms Found.Pnp43.stE
#print axioms Found.Pnp43.stq
#print axioms Found.Pnp43.selq
#print axioms Found.Pnp43.ltT
#print axioms Found.Pnp43.trk_acc
#print axioms Found.Pnp43.stL
#print axioms Found.Pnp43.syL
#print axioms Found.Pnp43.stC
#print axioms Found.Pnp43.syC
#print axioms Found.Pnp43.stR
#print axioms Found.Pnp43.syR
#print axioms Found.Pnp43.rl_eq
#print axioms Found.Pnp43.rr_eq
#print axioms Found.Pnp43.wr_eq
#print axioms Found.Pnp43.step_inside
#print axioms Found.Pnp43.step_boundary
