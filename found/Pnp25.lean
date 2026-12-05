/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 25. found/Pnp25 -- the window clauses of one time and cell as a block (CL3b, 6).

  For time t and cell j, the window clauses of the tableau (Pnp9: for every bit b < k and
  every pattern p of the 3k neighbourhood bits, the clause "neighbourhood differs from p,
  or bit b of cell j at time t+1 is d p b") are written by one straight-line block whose
  counters are held in registers RT (t), RT1 (t+1), RL (the left cell), RJ (j), RR (j+1).
  Proved: with those counts, the bits of the block are exactly the encodings (Pnp19) of
  those clauses, each after its CNF marker 1, in the order of the tableau CNF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp24

namespace Found.Pnp25

open Found.Pnp8 (wc mapCl window allBits)
open Found.Pnp9 (V readV nbV leftIdx forR)
open Found.Pnp19 (un encLit encCl app_assoc')
open Found.Pnp24 (Op bits)

/-! ## Encodings of literal lists and clause lists -/

def encLs : List (Bool × V) -> List Bool
  | [] => []
  | l :: c => true :: (encLit l ++ encLs c)

def encList : List (List (Bool × V)) -> List Bool
  | [] => []
  | c :: f => true :: (encCl c ++ encList f)

theorem encCl_app : forall (A B : List (Bool × V)), encCl (A ++ B) = encLs A ++ encCl B := by
  intro A
  induction A with
  | nil => intro B; rfl
  | cons l A ih =>
    intro B
    show true :: (encLit l ++ encCl (A ++ B)) = true :: ((encLit l ++ encLs A) ++ encCl B)
    rw [ih, app_assoc']

theorem encList_app : forall (A B : List (List (Bool × V))), encList (A ++ B) = encList A ++ encList B := by
  intro A
  induction A with
  | nil => intro B; rfl
  | cons c A ih =>
    intro B
    show true :: (encCl c ++ encList (A ++ B)) = true :: ((encCl c ++ encList A) ++ encList B)
    rw [ih, app_assoc']

theorem wc_app : forall (ys : List V) (p : List Bool) (tl : List (Bool × V)), wc ys p tl = wc ys p [] ++ tl := by
  intro ys
  induction ys with
  | nil => intro p tl; rfl
  | cons y ys ih =>
    intro p tl
    cases p with
    | nil => rfl
    | cons q p => exact congrArg (fun t => (!q, y) :: t) (ih p tl)

theorem bits_app (cnt : Nat -> Nat) : forall (A B : List Op), bits cnt (A ++ B) = bits cnt A ++ bits cnt B := by
  intro A
  induction A with
  | nil => intro B; rfl
  | cons op A ih =>
    intro B
    cases op with
    | emit w =>
      show w ++ bits cnt (A ++ B) = (w ++ bits cnt A) ++ bits cnt B
      rw [ih, app_assoc']
    | un R =>
      show un (cnt R) ++ bits cnt (A ++ B) = (un (cnt R) ++ bits cnt A) ++ bits cnt B
      rw [ih, app_assoc']

/-! ## Literals read from registers -/

def ysOf (cnt : Nat -> Nat) (t : Nat) : List (Nat × Nat) -> List V
  | [] => []
  | (R, b) :: ds => (t, (cnt R, b)) :: ysOf cnt t ds

def dR (R : Nat) : Nat -> Nat -> List (Nat × Nat)
  | _, 0 => []
  | b, n + 1 => (R, b) :: dR R (b + 1) n

theorem ysOf_dR (cnt : Nat -> Nat) (t R : Nat) : forall n b0, ysOf cnt t (dR R b0 n) = readV t (cnt R) b0 n := by
  intro n
  induction n with
  | zero => intro b0; rfl
  | succ n ih => intro b0; exact congrArg (fun l => (t, (cnt R, b0)) :: l) (ih (b0 + 1))

theorem ysOf_app (cnt : Nat -> Nat) (t : Nat) : forall (A B : List (Nat × Nat)), ysOf cnt t (A ++ B) = ysOf cnt t A ++ ysOf cnt t B := by
  intro A
  induction A with
  | nil => intro B; rfl
  | cons d A ih =>
    intro B
    cases d with
    | mk R b => exact congrArg (fun l => (t, (cnt R, b)) :: l) (ih B)

def litOps (RT : Nat) : List (Nat × Nat) -> List Bool -> List Op
  | [], _ => []
  | _ :: _, [] => []
  | (R, b) :: ds, q :: p => [.emit [true, !q], .un RT, .un R, .emit (un b)] ++ litOps RT ds p

theorem litOps_bits (cnt : Nat -> Nat) (RT t : Nat) (hT : cnt RT = t) :
    forall (ds : List (Nat × Nat)) (p : List Bool), bits cnt (litOps RT ds p) = encLs (wc (ysOf cnt t ds) p []) := by
  intro ds
  induction ds with
  | nil => intro p; rfl
  | cons d ds ih =>
    intro p
    cases d with
    | mk R b =>
      cases p with
      | nil => rfl
      | cons q p =>
        show bits cnt ([.emit [true, !q], .un RT, .un R, .emit (un b)] ++ litOps RT ds p) =
          true :: (((!q) :: (un t ++ (un (cnt R) ++ un b))) ++ encLs (wc (ysOf cnt t ds) p []))
        rw [bits_app, ih p]
        show [true, !q] ++ (un (cnt RT) ++ (un (cnt R) ++ (un b ++ []))) ++ encLs (wc (ysOf cnt t ds) p []) = _
        rw [hT, Found.Pnp23.app_nil'' (un b)]
        show true :: ((!q) :: (un t ++ (un (cnt R) ++ un b)) ++ _) = _
        rfl

/-! ## One clause, one pattern list, all bits -/

def clauseOps (RT RT1 RJ : Nat) (ds : List (Nat × Nat)) (dbit : Bool) (b : Nat) (p : List Bool) : List Op :=
  litOps RT ds p ++ [.emit [true, dbit], .un RT1, .un RJ, .emit (un b), .emit [false]]

theorem clause_bits (cnt : Nat -> Nat) (RT RT1 RJ t j : Nat) (hT : cnt RT = t) (hT1 : cnt RT1 = t + 1) (hJ : cnt RJ = j)
    (ds : List (Nat × Nat)) (dbit : Bool) (b : Nat) (p : List Bool) :
    bits cnt (clauseOps RT RT1 RJ ds dbit b p) = encCl (wc (ysOf cnt t ds) p [(dbit, (t + 1, (j, b)))]) := by
  show bits cnt (litOps RT ds p ++ _) = _
  rw [bits_app, litOps_bits cnt RT t hT, wc_app (ysOf cnt t ds) p [(dbit, (t + 1, (j, b)))], encCl_app]
  show _ ++ ([true, dbit] ++ (un (cnt RT1) ++ (un (cnt RJ) ++ (un b ++ ([false] ++ []))))) = _
  rw [hT1, hJ]
  show encLs (wc (ysOf cnt t ds) p []) ++ (true :: dbit :: (un (t + 1) ++ (un j ++ (un b ++ [false])))) =
    encLs (wc (ysOf cnt t ds) p []) ++ (true :: dbit :: ((un (t + 1) ++ (un j ++ un b)) ++ [false]))
  rw [app_assoc', app_assoc']

def patOps (RT RT1 RJ : Nat) (ds : List (Nat × Nat)) (d : List Bool -> Bool) (b : Nat) : List (List Bool) -> List Op
  | [] => []
  | p :: ps => (.emit [true] :: clauseOps RT RT1 RJ ds (d p) b p) ++ patOps RT RT1 RJ ds d b ps

theorem patOps_bits (cnt : Nat -> Nat) (RT RT1 RJ t j : Nat) (hT : cnt RT = t) (hT1 : cnt RT1 = t + 1) (hJ : cnt RJ = j)
    (ds : List (Nat × Nat)) (d : List Bool -> Bool) (b : Nat) :
    forall ps, bits cnt (patOps RT RT1 RJ ds d b ps) = encList (mapCl (ysOf cnt t ds) (t + 1, (j, b)) d ps) := by
  intro ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show bits cnt ((.emit [true] :: clauseOps RT RT1 RJ ds (d p) b p) ++ patOps RT RT1 RJ ds d b ps) =
      true :: (encCl (wc (ysOf cnt t ds) p [(d p, (t + 1, (j, b)))]) ++ encList (mapCl (ysOf cnt t ds) (t + 1, (j, b)) d ps))
    rw [bits_app, ih]
    show ([true] ++ bits cnt (clauseOps RT RT1 RJ ds (d p) b p)) ++ _ = _
    rw [clause_bits cnt RT RT1 RJ t j hT hT1 hJ]
    rfl

/-- The neighbourhood description: k bits of the left cell, of j, of j + 1. -/
def nbD (RL RJ RR k : Nat) : List (Nat × Nat) := dR RL 0 k ++ (dR RJ 0 k ++ dR RR 0 k)

def bOps (RT RT1 RL RJ RR k : Nat) (delta : List Bool -> Nat -> Bool) : Nat -> List Op
  | 0 => []
  | b + 1 => bOps RT RT1 RL RJ RR k delta b ++
      patOps RT RT1 RJ (nbD RL RJ RR k) (fun p => delta p b) b (allBits (k + (k + k)))

/-- The block of time t and cell j writes the window clauses of (t, j), in tableau order. -/
theorem bOps_bits (cnt : Nat -> Nat) (RT RT1 RL RJ RR k W t j : Nat) (delta : List Bool -> Nat -> Bool)
    (hT : cnt RT = t) (hT1 : cnt RT1 = t + 1) (hL : cnt RL = leftIdx W j) (hJ : cnt RJ = j) (hR : cnt RR = j + 1) :
    forall n, bits cnt (bOps RT RT1 RL RJ RR k delta n) =
      encList (forR n fun b => window (nbV k W t j) (t + 1, (j, b)) (fun p => delta p b) (k + (k + k))) := by
  have hys : ysOf cnt t (nbD RL RJ RR k) = nbV k W t j := by
    show ysOf cnt t (dR RL 0 k ++ (dR RJ 0 k ++ dR RR 0 k)) = _
    rw [ysOf_app, ysOf_app, ysOf_dR, ysOf_dR, ysOf_dR, hL, hJ, hR]
    rfl
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show bits cnt (bOps RT RT1 RL RJ RR k delta n ++ _) = encList (forR n _ ++ _)
    rw [bits_app, ih, encList_app, patOps_bits cnt RT RT1 RJ t j hT hT1 hJ, hys]
    rfl

end Found.Pnp25

#print axioms Found.Pnp25.encCl_app
#print axioms Found.Pnp25.encList_app
#print axioms Found.Pnp25.wc_app
#print axioms Found.Pnp25.bits_app
#print axioms Found.Pnp25.ysOf_dR
#print axioms Found.Pnp25.ysOf_app
#print axioms Found.Pnp25.litOps_bits
#print axioms Found.Pnp25.clause_bits
#print axioms Found.Pnp25.patOps_bits
#print axioms Found.Pnp25.bOps_bits
