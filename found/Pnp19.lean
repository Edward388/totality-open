/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 19. found/Pnp19 -- bit encoding of CNFs (Cook-Levin CL3a).

  A CNF over variables (t, (j, b)) is written as a bit string: numbers in unary
  (n ones then a zero), a literal as its polarity bit and its three numbers, a clause as
  its literals each after a 1 and a closing 0, a CNF as its clauses each after a 1 and a
  closing 0. Proved: decoding inverts encoding (so the encoding is injective), and hence
  the bit language SAT = { y : y encodes a satisfiable CNF } contains enc (red x) exactly
  when x is in the verifier's language (with Pnp18.cl1). The unary numbers keep the size
  polynomial for the reduction (variables are below T, W, k). Written with ASCII forms
  only. CIC dependence: none.
-/
import found.Pnp9

namespace Found.Pnp19

open Found.Pnp8 (cnfv)
open Found.Pnp9 (V)

/-! ## Encoding -/

def un : Nat -> List Bool
  | 0 => [false]
  | n + 1 => true :: un n

def encLit (l : Bool × V) : List Bool := l.1 :: (un l.2.1 ++ (un l.2.2.1 ++ un l.2.2.2))

def encCl : List (Bool × V) -> List Bool
  | [] => [false]
  | l :: c => true :: (encLit l ++ encCl c)

def encCNF : List (List (Bool × V)) -> List Bool
  | [] => [false]
  | c :: f => true :: (encCl c ++ encCNF f)

/-! ## Decoding -/

def bindN (o : Option (Nat × List Bool)) : Option (Nat × List Bool) :=
  match o with
  | some (n, r) => some (n + 1, r)
  | none => none

def decUn : List Bool -> Option (Nat × List Bool)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => bindN (decUn r)

theorem app_assoc' {α : Type} (A B C : List α) : (A ++ B) ++ C = A ++ (B ++ C) := by
  induction A with
  | nil => rfl
  | cons a A ih => exact congrArg (fun t => a :: t) ih

theorem decUn_un (r : List Bool) : forall n, decUn (un n ++ r) = some (n, r) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show bindN (decUn (un n ++ r)) = some (n + 1, r)
    rw [ih]; rfl

def decLit (y : List Bool) : Option ((Bool × V) × List Bool) :=
  match y with
  | [] => none
  | p :: r =>
    match decUn r with
    | none => none
    | some (t, r1) =>
      match decUn r1 with
      | none => none
      | some (j, r2) =>
        match decUn r2 with
        | none => none
        | some (b, r3) => some ((p, (t, (j, b))), r3)

theorem decLit_enc (l : Bool × V) (r : List Bool) : decLit (encLit l ++ r) = some (l, r) := by
  cases l with
  | mk p v =>
    cases v with
    | mk t jb =>
      cases jb with
      | mk j b =>
        show decLit (p :: ((un t ++ (un j ++ un b)) ++ r)) = some ((p, (t, (j, b))), r)
        rw [app_assoc', app_assoc']
        show (match decUn (un t ++ (un j ++ (un b ++ r))) with
          | none => none
          | some (t', r1) =>
            match decUn r1 with
            | none => none
            | some (j', r2) =>
              match decUn r2 with
              | none => none
              | some (b', r3) => some ((p, (t', (j', b'))), r3)) = _
        rw [decUn_un]
        show (match decUn (un j ++ (un b ++ r)) with
            | none => none
            | some (j', r2) =>
              match decUn r2 with
              | none => none
              | some (b', r3) => some ((p, (t, (j', b'))), r3)) = _
        rw [decUn_un]
        show (match decUn (un b ++ r) with
              | none => none
              | some (b', r3) => some ((p, (t, (j, b'))), r3)) = _
        rw [decUn_un]
        try rfl

/-- Decoding with fuel (the fuel bounds the number of items; the input length is enough). -/
def decCl : Nat -> List Bool -> Option (List (Bool × V) × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | fuel + 1, true :: r =>
    match decLit r with
    | none => none
    | some (l, r1) =>
      match decCl fuel r1 with
      | none => none
      | some (c, r2) => some (l :: c, r2)

def decCNF : Nat -> List Bool -> Option (List (List (Bool × V)) × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | fuel + 1, true :: r =>
    match decCl fuel r with
    | none => none
    | some (c, r1) =>
      match decCNF fuel r1 with
      | none => none
      | some (f, r2) => some (c :: f, r2)

theorem decCl_enc (r : List Bool) : forall (c : List (Bool × V)) (fuel : Nat), c.length < fuel ->
    decCl fuel (encCl c ++ r) = some (c, r) := by
  intro c
  induction c with
  | nil => intro fuel h; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel => rfl
  | cons l c ih => intro fuel h; cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      show (match decLit ((encLit l ++ encCl c) ++ r) with
        | none => none
        | some (l, r1) =>
          match decCl fuel r1 with
          | none => none
          | some (c, r2) => some (l :: c, r2)) = some (l :: c, r)
      rw [app_assoc', decLit_enc]
      show (match decCl fuel (encCl c ++ r) with
        | none => none
        | some (c', r2) => some (l :: c', r2)) = some (l :: c, r)
      rw [ih fuel (Nat.lt_of_succ_lt_succ h)]
      try rfl

theorem len_encCl : forall c : List (Bool × V), c.length < (encCl c).length := by
  intro c
  induction c with
  | nil => exact Nat.zero_lt_succ 0
  | cons l c ih =>
    show c.length + 1 < (encLit l ++ encCl c).length + 1
    apply Nat.succ_lt_succ
    rw [Found.Pnp9.length_app]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_left _ _)

theorem decCNF_enc (r : List Bool) : forall (f : List (List (Bool × V))) (fuel : Nat),
    (encCNF f).length <= fuel -> decCNF fuel (encCNF f ++ r) = some (f, r) := by
  intro f
  induction f with
  | nil => intro fuel h; cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ fuel => rfl
  | cons c f ih => intro fuel h; cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ fuel =>
      have h' : (encCl c ++ encCNF f).length <= fuel := Nat.le_of_succ_le_succ h
      rw [Found.Pnp9.length_app] at h'
      show (match decCl fuel ((encCl c ++ encCNF f) ++ r) with
        | none => none
        | some (c, r1) =>
          match decCNF fuel r1 with
          | none => none
          | some (f, r2) => some (c :: f, r2)) = some (c :: f, r)
      rw [app_assoc', decCl_enc (encCNF f ++ r) c fuel
        (Nat.lt_of_lt_of_le (len_encCl c) (Nat.le_trans (Nat.le_add_right _ _) h'))]
      show (match decCNF fuel (encCNF f ++ r) with
        | none => none
        | some (f', r2) => some (c :: f', r2)) = some (c :: f, r)
      rw [ih fuel (Nat.le_trans (Nat.le_add_left _ _) h')]
      try rfl

/-- Decoding the whole string. -/
def decode (y : List Bool) : Option (List (List (Bool × V)) × List Bool) := decCNF y.length y

theorem app_nil' {α : Type} : forall A : List α, A ++ [] = A := by
  intro A
  induction A with
  | nil => rfl
  | cons a A ih => exact congrArg (fun t => a :: t) ih

theorem decode_enc (f : List (List (Bool × V))) : decode (encCNF f) = some (f, []) := by
  have h := decCNF_enc [] f (encCNF f).length (Nat.le_refl _)
  rw [app_nil'] at h
  exact h

/-- The encoding is injective. -/
theorem enc_inj (f g : List (List (Bool × V))) (h : encCNF f = encCNF g) : f = g := by
  have hf := decode_enc f
  rw [h, decode_enc g] at hf
  exact (congrArg Prod.fst (Option.some.inj hf)).symm

/-! ## The bit language SAT -/

def SatB (y : List Bool) : Prop :=
  Exists fun f : List (List (Bool × V)) => encCNF f = y /\ Exists fun s : V -> Bool => cnfv s f = true

theorem satB_enc (f : List (List (Bool × V))) :
    (SatB (encCNF f) -> Exists fun s : V -> Bool => cnfv s f = true) /\
    ((Exists fun s : V -> Bool => cnfv s f = true) -> SatB (encCNF f)) :=
  And.intro (fun h => Exists.elim h fun g hg => by rw [enc_inj g f hg.1] at hg; exact hg.2)
    (fun h => Exists.intro f (And.intro rfl h))

end Found.Pnp19

#print axioms Found.Pnp19.app_assoc'
#print axioms Found.Pnp19.decUn_un
#print axioms Found.Pnp19.decLit_enc
#print axioms Found.Pnp19.decCl_enc
#print axioms Found.Pnp19.len_encCl
#print axioms Found.Pnp19.decCNF_enc
#print axioms Found.Pnp19.app_nil'
#print axioms Found.Pnp19.decode_enc
#print axioms Found.Pnp19.enc_inj
#print axioms Found.Pnp19.satB_enc
