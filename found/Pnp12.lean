/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 12. found/Pnp12 -- a Turing machine as a local machine (one step).

  A one-tape Turing machine with states as bit lists of length m: from state q reading s
  it moves to next q s, writes write q s and moves right iff right q s. A configuration
  (tape, pos, q) is laid out on cells of k = m + 2 bits: bit 0 the symbol, bit 1 "the head
  is here", bits 2.. the state where the head is (false elsewhere). The local rule reads
  the left, own and right cells. Proved: one step of the width-W local machine (Pnp10)
  on the layout of a configuration is the layout of the next configuration, at every
  cell j <= W, when the head is at a cell p + 1 with p + 2 < W, the boundary cell W holds
  false and the state has m bits.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp11
import found.Pnp7

namespace Found.Pnp12

open Found.Pnp1 (read)
open Found.Pnp7 (nthd read_nthd length_read)
open Found.Pnp9 (leftIdx)
open Found.Pnp10 (Conf nbC stepW gate read_ext_k beq_refl)

structure TM where
  m : Nat
  next : List Bool -> Bool -> List Bool
  write : List Bool -> Bool -> Bool
  right : List Bool -> Bool -> Bool

def sel : Bool -> Bool -> Bool -> Bool
  | true, x, _ => x
  | false, _, y => y

def selN : Bool -> Nat -> Nat -> Nat
  | true, x, _ => x
  | false, _, y => y

variable (M : TM)

/-! ## The local rule -/

def stG (g : Nat -> Bool) : List Bool := read (fun i => g (i + 2)) 0 M.m
def lb (L : List Bool) (i : Nat) : Bool := nthd L i
def cb (L : List Bool) (i : Nat) : Bool := nthd L (M.m + 2 + i)
def rb (L : List Bool) (i : Nat) : Bool := nthd L (M.m + 2 + (M.m + 2 + i))

def rule (L : List Bool) : Nat -> Bool
  | 0 => sel (cb M L 1) (M.write (stG M (cb M L)) (cb M L 0)) (cb M L 0)
  | 1 => (lb L 1 && M.right (stG M (lb L)) (lb L 0)) ||
         (rb M L 1 && !(M.right (stG M (rb M L)) (rb M L 0)))
  | i + 2 => ((lb L 1 && M.right (stG M (lb L)) (lb L 0)) && nthd (M.next (stG M (lb L)) (lb L 0)) i) ||
             ((rb M L 1 && !(M.right (stG M (rb M L)) (rb M L 0))) &&
               nthd (M.next (stG M (rb M L)) (rb M L 0)) i)

/-! ## Layout and Turing step -/

def cellBit (s h : Bool) (q : List Bool) : Nat -> Bool
  | 0 => s
  | 1 => h
  | i + 2 => h && nthd q i

def encC (tape : Nat -> Bool) (pos : Nat) (q : List Bool) : Conf :=
  fun j b => cellBit (tape j) (Nat.beq j pos) q b

def tapeN (tape : Nat -> Bool) (pos : Nat) (q : List Bool) : Nat -> Bool :=
  fun j => sel (Nat.beq j pos) (M.write q (tape pos)) (tape j)

def posN (tape : Nat -> Bool) (pos : Nat) (q : List Bool) : Nat :=
  selN (M.right q (tape pos)) (pos + 1) (pos - 1)

def qN (tape : Nat -> Bool) (pos : Nat) (q : List Bool) : List Bool := M.next q (tape pos)

/-! ## List access -/

theorem nthd_app_l : forall (A B : List Bool) (i : Nat), i < A.length -> nthd (A ++ B) i = nthd A i := by
  intro A
  induction A with
  | nil => intro B i h; exact False.elim (Nat.not_lt_zero i h)
  | cons a A ih =>
    intro B i h
    cases i with
    | zero => rfl
    | succ i => exact ih B i (Nat.lt_of_succ_lt_succ h)

theorem nthd_app_r : forall (A B : List Bool) (i : Nat), nthd (A ++ B) (A.length + i) = nthd B i := by
  intro A
  induction A with
  | nil => intro B i; exact congrArg (nthd B) (Nat.zero_add i)
  | cons a A ih =>
    intro B i
    show nthd (a :: (A ++ B)) (A.length + 1 + i) = nthd B i
    rw [Nat.add_right_comm]
    exact ih B i

theorem nthd_read (f : Nat -> Bool) : forall (n s i : Nat), i < n -> nthd (read f s n) i = f (s + i) := by
  intro n
  induction n with
  | zero => intro s i h; exact False.elim (Nat.not_lt_zero i h)
  | succ n ih =>
    intro s i h
    cases i with
    | zero => rfl
    | succ i =>
      exact (ih (s + 1) i (Nat.lt_of_succ_lt_succ h)).trans (congrArg f (Nat.succ_add s i))

theorem accL (c : Conf) (k W j i : Nat) (hi : i < k) : nthd (nbC c k W j) i = c (leftIdx W j) i := by
  show nthd (read (c (leftIdx W j)) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)) i = _
  rw [nthd_app_l _ _ i (by rw [length_read]; exact hi), nthd_read _ k 0 i hi, Nat.zero_add]

theorem accC (c : Conf) (k W j i : Nat) (hi : i < k) : nthd (nbC c k W j) (k + i) = c j i := by
  show nthd (read (c (leftIdx W j)) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)) (k + i) = _
  have h := nthd_app_r (read (c (leftIdx W j)) 0 k) (read (c j) 0 k ++ read (c (j + 1)) 0 k) i
  rw [length_read] at h
  rw [h, nthd_app_l _ _ i ((length_read _ k 0).symm ▸ hi), nthd_read _ k 0 i hi, Nat.zero_add]

theorem accR (c : Conf) (k W j i : Nat) (hi : i < k) : nthd (nbC c k W j) (k + (k + i)) = c (j + 1) i := by
  show nthd (read (c (leftIdx W j)) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)) (k + (k + i)) = _
  have h1 := nthd_app_r (read (c (leftIdx W j)) 0 k) (read (c j) 0 k ++ read (c (j + 1)) 0 k) (k + i)
  have h2 := nthd_app_r (read (c j) 0 k) (read (c (j + 1)) 0 k) i
  rw [length_read] at h1 h2
  rw [h1, h2, nthd_read _ k 0 i hi, Nat.zero_add]

/-! ## The head substitution -/

theorem stq (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (hq : q.length = M.m)
    (f : List Bool -> Bool -> Bool) (x : Nat) :
    (Nat.beq x pos && f (read (fun i => encC tape pos q x (i + 2)) 0 M.m) (tape x)) =
    (Nat.beq x pos && f q (tape pos)) := by
  show (Nat.beq x pos && f (read (fun i => Nat.beq x pos && nthd q i) 0 M.m) (tape x)) = _
  cases h : Nat.beq x pos with
  | false => rfl
  | true =>
    have e : x = pos := Found.Pnp2.beq_eq x pos h
    have r : read (fun i => true && nthd q i) 0 M.m = q := by
      rw [← hq]; exact read_nthd q
    rw [r, e]

theorem selq (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (hq : q.length = M.m)
    (f : List Bool -> Bool -> Bool) (x : Nat) (y : Bool) :
    sel (Nat.beq x pos) (f (read (fun i => encC tape pos q x (i + 2)) 0 M.m) (tape x)) y =
    sel (Nat.beq x pos) (f q (tape pos)) y := by
  show sel (Nat.beq x pos) (f (read (fun i => Nat.beq x pos && nthd q i) 0 M.m) (tape x)) y = _
  cases h : Nat.beq x pos with
  | false => rfl
  | true =>
    have e : x = pos := Found.Pnp2.beq_eq x pos h
    have r : read (fun i => true && nthd q i) 0 M.m = q := by
      rw [← hq]; exact read_nthd q
    rw [r, e]

/-! ## Accessors on the layout -/

def nbE (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (W j : Nat) : List Bool :=
  nbC (encC tape pos q) (M.m + 2) W j

theorem lt0 : 0 < M.m + 2 := Nat.zero_lt_succ _
theorem lt1 : 1 < M.m + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
theorem ltS (i : Nat) (h : i < M.m) : i + 2 < M.m + 2 := Nat.succ_lt_succ (Nat.succ_lt_succ h)

theorem stL (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (lb (nbE M tape pos q W j)) = read (fun i => encC tape pos q (leftIdx W j) (i + 2)) 0 M.m :=
  read_ext_k _ _ M.m (fun i hi => accL (encC tape pos q) (M.m + 2) W j (i + 2) (ltS M i hi))

theorem stC (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (cb M (nbE M tape pos q W j)) = read (fun i => encC tape pos q j (i + 2)) 0 M.m :=
  read_ext_k _ _ M.m (fun i hi => accC (encC tape pos q) (M.m + 2) W j (i + 2) (ltS M i hi))

theorem stR (tape : Nat -> Bool) (pos : Nat) (q : List Bool) (W j : Nat) :
    stG M (rb M (nbE M tape pos q W j)) = read (fun i => encC tape pos q (j + 1) (i + 2)) 0 M.m :=
  read_ext_k _ _ M.m (fun i hi => accR (encC tape pos q) (M.m + 2) W j (i + 2) (ltS M i hi))

/-! ## Bool and position facts -/

theorem g1 (a c : Bool) : ((a && true) || (c && !true)) = a := by cases a <;> cases c <;> rfl
theorem g2 (a c : Bool) : ((a && false) || (c && !false)) = c := by cases a <;> cases c <;> rfl
theorem g3 (a c y : Bool) : ((a && (true && y)) || (c && (!true && y))) = (a && y) := by
  cases a <;> cases c <;> cases y <;> rfl
theorem g4 (a c y : Bool) : ((a && (false && y)) || (c && (!false && y))) = (c && y) := by
  cases a <;> cases c <;> cases y <;> rfl
theorem and_assoc3 (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by cases a <;> rfl

theorem beqW (W p : Nat) (h : p + 1 < W) : Nat.beq W (p + 1) = false :=
  Found.Pnp2.beq_false_of_ne W (p + 1) (fun e => Nat.ne_of_lt h e.symm)

/-- The head bit after a step: it comes from the left cell moving right or the right cell
moving left. -/
theorem head_eq (W p j : Nat) (hW : p + 1 < W) (R : Bool) :
    ((Nat.beq (leftIdx W j) (p + 1) && R) || (Nat.beq (j + 1) (p + 1) && !R)) =
    Nat.beq j (selN R (p + 1 + 1) (p + 1 - 1)) := by
  cases R with
  | true =>
    rw [g1]
    cases j with
    | zero => exact beqW W p hW
    | succ j => rfl
  | false => rw [g2]; rfl

theorem head_eq2 (W p j : Nat) (hW : p + 1 < W) (R y : Bool) :
    ((Nat.beq (leftIdx W j) (p + 1) && (R && y)) || (Nat.beq (j + 1) (p + 1) && (!R && y))) =
    (Nat.beq j (selN R (p + 1 + 1) (p + 1 - 1)) && y) := by
  cases R with
  | true =>
    rw [g3]
    cases j with
    | zero => exact congrArg (fun t => t && y) (beqW W p hW)
    | succ j => rfl
  | false => rw [g4]; rfl

/-! ## One step -/

theorem step_inside (tape : Nat -> Bool) (p : Nat) (q : List Bool) (hq : q.length = M.m)
    (W : Nat) (hW : p + 2 < W) (j : Nat) (hj : j < W) (b : Nat) :
    stepW (rule M) (M.m + 2) W (encC tape (p + 1) q) j b =
    encC (tapeN M tape (p + 1) q) (posN M tape (p + 1) q) (qN M tape (p + 1) q) j b := by
  have hW1 : p + 1 < W := Nat.lt_of_succ_lt hW
  show gate (Nat.beq j W) (rule M (nbE M tape (p + 1) q W j) b) = _
  rw [Found.Pnp2.beq_false_of_ne j W (Nat.ne_of_lt hj)]
  have l0 : lb (nbE M tape (p + 1) q W j) 0 = tape (leftIdx W j) := accL (encC tape (p + 1) q) (M.m + 2) W j 0 (lt0 M)
  have l1 : lb (nbE M tape (p + 1) q W j) 1 = Nat.beq (leftIdx W j) (p + 1) := accL (encC tape (p + 1) q) (M.m + 2) W j 1 (lt1 M)
  have c0 : cb M (nbE M tape (p + 1) q W j) 0 = tape j := accC (encC tape (p + 1) q) (M.m + 2) W j 0 (lt0 M)
  have c1 : cb M (nbE M tape (p + 1) q W j) 1 = Nat.beq j (p + 1) := accC (encC tape (p + 1) q) (M.m + 2) W j 1 (lt1 M)
  have r0 : rb M (nbE M tape (p + 1) q W j) 0 = tape (j + 1) := accR (encC tape (p + 1) q) (M.m + 2) W j 0 (lt0 M)
  have r1 : rb M (nbE M tape (p + 1) q W j) 1 = Nat.beq (j + 1) (p + 1) := accR (encC tape (p + 1) q) (M.m + 2) W j 1 (lt1 M)
  match b with
  | 0 =>
    show sel (cb M (nbE M tape (p + 1) q W j) 1)
      (M.write (stG M (cb M (nbE M tape (p + 1) q W j))) (cb M (nbE M tape (p + 1) q W j) 0))
      (cb M (nbE M tape (p + 1) q W j) 0) = sel (Nat.beq j (p + 1)) (M.write q (tape (p + 1))) (tape j)
    rw [c1, stC, c0]
    exact selq M tape (p + 1) q hq M.write j (tape j)
  | 1 =>
    show ((lb (nbE M tape (p + 1) q W j) 1 && M.right (stG M (lb (nbE M tape (p + 1) q W j))) (lb (nbE M tape (p + 1) q W j) 0)) ||
         (rb M (nbE M tape (p + 1) q W j) 1 && !(M.right (stG M (rb M (nbE M tape (p + 1) q W j))) (rb M (nbE M tape (p + 1) q W j) 0)))) =
      Nat.beq j (selN (M.right q (tape (p + 1))) (p + 1 + 1) (p + 1 - 1))
    rw [l1, stL, l0, r1, stR, r0]
    have hL : (Nat.beq (leftIdx W j) (p + 1) &&
        M.right (read (fun i => encC tape (p + 1) q (leftIdx W j) (i + 2)) 0 M.m) (tape (leftIdx W j))) =
        (Nat.beq (leftIdx W j) (p + 1) && M.right q (tape (p + 1))) :=
      stq M tape (p + 1) q hq M.right (leftIdx W j)
    have hR : (Nat.beq (j + 1) (p + 1) &&
        !(M.right (read (fun i => encC tape (p + 1) q (j + 1) (i + 2)) 0 M.m) (tape (j + 1)))) =
        (Nat.beq (j + 1) (p + 1) && !(M.right q (tape (p + 1)))) :=
      stq M tape (p + 1) q hq (fun a s => !(M.right a s)) (j + 1)
    rw [hL, hR]
    exact head_eq W p j hW1 _
  | i + 2 =>
    show (((lb (nbE M tape (p + 1) q W j) 1 && M.right (stG M (lb (nbE M tape (p + 1) q W j))) (lb (nbE M tape (p + 1) q W j) 0)) &&
            nthd (M.next (stG M (lb (nbE M tape (p + 1) q W j))) (lb (nbE M tape (p + 1) q W j) 0)) i) ||
         ((rb M (nbE M tape (p + 1) q W j) 1 && !(M.right (stG M (rb M (nbE M tape (p + 1) q W j))) (rb M (nbE M tape (p + 1) q W j) 0))) &&
            nthd (M.next (stG M (rb M (nbE M tape (p + 1) q W j))) (rb M (nbE M tape (p + 1) q W j) 0)) i)) =
      (Nat.beq j (selN (M.right q (tape (p + 1))) (p + 1 + 1) (p + 1 - 1)) && nthd (M.next q (tape (p + 1))) i)
    rw [l1, stL, l0, r1, stR, r0, and_assoc3, and_assoc3]
    have hL : (Nat.beq (leftIdx W j) (p + 1) &&
        (M.right (read (fun i => encC tape (p + 1) q (leftIdx W j) (i + 2)) 0 M.m) (tape (leftIdx W j)) &&
         nthd (M.next (read (fun i => encC tape (p + 1) q (leftIdx W j) (i + 2)) 0 M.m) (tape (leftIdx W j))) i)) =
        (Nat.beq (leftIdx W j) (p + 1) && (M.right q (tape (p + 1)) && nthd (M.next q (tape (p + 1))) i)) :=
      stq M tape (p + 1) q hq (fun a s => M.right a s && nthd (M.next a s) i) (leftIdx W j)
    have hR : (Nat.beq (j + 1) (p + 1) &&
        (!(M.right (read (fun i => encC tape (p + 1) q (j + 1) (i + 2)) 0 M.m) (tape (j + 1))) &&
         nthd (M.next (read (fun i => encC tape (p + 1) q (j + 1) (i + 2)) 0 M.m) (tape (j + 1))) i)) =
        (Nat.beq (j + 1) (p + 1) && (!(M.right q (tape (p + 1))) && nthd (M.next q (tape (p + 1))) i)) :=
      stq M tape (p + 1) q hq (fun a s => !(M.right a s) && nthd (M.next a s) i) (j + 1)
    rw [hL, hR]
    exact head_eq2 W p j hW1 _ _

/-- At the boundary cell W the local machine writes false, and so does the layout of the
next configuration when the head stays inside and the tape is false at W. -/
theorem step_boundary (tape : Nat -> Bool) (p : Nat) (q : List Bool) (W : Nat) (hW : p + 2 < W)
    (htW : tape W = false) (b : Nat) :
    stepW (rule M) (M.m + 2) W (encC tape (p + 1) q) W b =
    encC (tapeN M tape (p + 1) q) (posN M tape (p + 1) q) (qN M tape (p + 1) q) W b := by
  have hW1 : p + 1 < W := Nat.lt_of_succ_lt hW
  have hpos : Nat.beq W (posN M tape (p + 1) q) = false := by
    show Nat.beq W (selN (M.right q (tape (p + 1))) (p + 1 + 1) (p + 1 - 1)) = false
    cases M.right q (tape (p + 1)) with
    | true => exact Found.Pnp2.beq_false_of_ne W (p + 2) (fun e => Nat.ne_of_lt hW e.symm)
    | false => exact Found.Pnp2.beq_false_of_ne W p (fun e => Nat.ne_of_lt (Nat.lt_of_succ_lt hW1) e.symm)
  show gate (Nat.beq W W) _ = cellBit (sel (Nat.beq W (p + 1)) (M.write q (tape (p + 1))) (tape W))
    (Nat.beq W (posN M tape (p + 1) q)) (qN M tape (p + 1) q) b
  rw [beq_refl W, beqW W p hW1, hpos]
  match b with
  | 0 => exact htW.symm
  | 1 => rfl
  | _ + 2 => rfl

end Found.Pnp12

#print axioms Found.Pnp12.nthd_app_l
#print axioms Found.Pnp12.nthd_app_r
#print axioms Found.Pnp12.nthd_read
#print axioms Found.Pnp12.accL
#print axioms Found.Pnp12.accC
#print axioms Found.Pnp12.accR
#print axioms Found.Pnp12.stq
#print axioms Found.Pnp12.selq
#print axioms Found.Pnp12.stL
#print axioms Found.Pnp12.stC
#print axioms Found.Pnp12.stR
#print axioms Found.Pnp12.g1
#print axioms Found.Pnp12.g2
#print axioms Found.Pnp12.g3
#print axioms Found.Pnp12.g4
#print axioms Found.Pnp12.and_assoc3
#print axioms Found.Pnp12.beqW
#print axioms Found.Pnp12.head_eq
#print axioms Found.Pnp12.head_eq2
#print axioms Found.Pnp12.step_inside
#print axioms Found.Pnp12.step_boundary
