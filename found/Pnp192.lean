/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 192. found/Pnp192 -- formulas as postfix words over a finite alphabet (second
  part of the Shannon--Riordan counting lemma O2).

    * Sym: gates and/or with an output negation flag, constants, variables with a flag;
      syms n: the 2n + 6 symbols over the variables below n;
    * run n w st: the stack machine on truth tables of length 2^n;
    * post ng F: the postfix word of F (negations pushed into the flags), of length
      2 gates(F) + 1, with letters in syms n when the variables of F are below n;
      run_post: running it pushes the table of F (negated when ng);
    * allSeq A k: all words of length k over A, |A|^k of them, holding every such word.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp191

namespace Found.Pnp192

open Found.Pnp1 (Fm ev gates)
open Found.Pnp8 (allBits)
open Found.Pnp191 (asg mapB VarsLt)

inductive Sym where
  | gAnd : Bool -> Sym
  | gOr : Bool -> Sym
  | lC : Bool -> Sym
  | lV : Nat -> Bool -> Sym

def nb (ng e : Bool) : Bool := cond ng (!e) e

theorem nb_not (ng e : Bool) : nb (!ng) e = nb ng (!e) := by
  cases ng <;> cases e <;> rfl

def zipW (op : Bool -> Bool -> Bool) : List Bool -> List Bool -> List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: s, b :: t => op a b :: zipW op s t

theorem zipW_map (op : Bool -> Bool -> Bool) (g h : List Bool -> Bool) : forall A : List (List Bool),
    zipW op (mapB g A) (mapB h A) = mapB (fun x => op (g x) (h x)) A
  | [] => rfl
  | x :: A => congrArg (List.cons (op (g x) (h x))) (zipW_map op g h A)

def stepS (n : Nat) : Sym -> List (List Bool) -> List (List Bool)
  | .lC b, st => mapB (fun _ => b) (allBits n) :: st
  | .lV i ng, st => mapB (fun x => nb ng (asg x i)) (allBits n) :: st
  | .gAnd _, [] => []
  | .gAnd _, [t] => [t]
  | .gAnd ng, t2 :: t1 :: st => zipW (fun a b => nb ng (a && b)) t1 t2 :: st
  | .gOr _, [] => []
  | .gOr _, [t] => [t]
  | .gOr ng, t2 :: t1 :: st => zipW (fun a b => nb ng (a || b)) t1 t2 :: st

def run (n : Nat) : List Sym -> List (List Bool) -> List (List Bool)
  | [], st => st
  | s :: w, st => run n w (stepS n s st)

theorem run_app (n : Nat) : forall (w v : List Sym) (st : List (List Bool)), run n (w ++ v) st = run n v (run n w st)
  | [], _, _ => rfl
  | s :: w, v, st => run_app n w v (stepS n s st)

def post (ng : Bool) : Fm -> List Sym
  | .var i => [.lV i ng]
  | .cst b => [.lC (nb ng b)]
  | .neg f => post (!ng) f
  | .and f g => post false f ++ (post false g ++ [.gAnd ng])
  | .or f g => post false f ++ (post false g ++ [.gOr ng])

def ttF (n : Nat) (ng : Bool) (F : Fm) : List Bool := mapB (fun x => nb ng (ev (asg x) F)) (allBits n)

theorem mapB_congr' (g h : List Bool -> Bool) (e : forall x, g x = h x) : forall A, mapB g A = mapB h A :=
  Found.Pnp191.mapB_congr g h e

theorem run_post (n : Nat) : forall (F : Fm) (ng : Bool) (st : List (List Bool)),
    run n (post ng F) st = ttF n ng F :: st
  | .var i, ng, st => rfl
  | .cst b, ng, st => rfl
  | .neg f, ng, st => by
    show run n (post (!ng) f) st = ttF n ng (.neg f) :: st
    rw [run_post n f (!ng) st]
    unfold ttF
    rw [mapB_congr' _ _ (fun x => nb_not ng (ev (asg x) f))]
    rfl
  | .and f g, ng, st => by
    show run n (post false f ++ (post false g ++ [.gAnd ng])) st = _
    rw [run_app, run_post n f false st, run_app, run_post n g false]
    show zipW (fun a b => nb ng (a && b)) (ttF n false f) (ttF n false g) :: st = _
    unfold ttF
    rw [zipW_map]
    rfl
  | .or f g, ng, st => by
    show run n (post false f ++ (post false g ++ [.gOr ng])) st = _
    rw [run_app, run_post n f false st, run_app, run_post n g false]
    show zipW (fun a b => nb ng (a || b)) (ttF n false f) (ttF n false g) :: st = _
    unfold ttF
    rw [zipW_map]
    rfl

theorem len_app {α : Type} : forall (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app a b, Nat.add_right_comm]

theorem ar (p : Nat) : forall q, p + p + 1 + (q + q + 1 + 1) = p + q + 1 + (p + q + 1) + 1
  | 0 => by
    show p + p + 1 + 1 + 1 = p + 1 + p + 1 + 1
    rw [Nat.add_right_comm p 1 p]
  | q + 1 => by
    show p + p + 1 + ((q + 1 + q) + 1 + 1 + 1) = (p + q + 1 + 1) + (p + q + 1) + 1 + 1
    rw [Nat.add_right_comm q 1 q, Nat.add_right_comm (p + q + 1) 1 (p + q + 1)]
    exact congrArg (fun t => t + 1 + 1) (ar p q)

theorem len_post : forall (F : Fm) (ng : Bool), (post ng F).length = gates F + gates F + 1
  | .var _, _ => rfl
  | .cst _, _ => rfl
  | .neg f, ng => len_post f (!ng)
  | .and f g, ng => by
    show (post false f ++ (post false g ++ [Sym.gAnd ng])).length = gates f + gates g + 1 + (gates f + gates g + 1) + 1
    rw [len_app, len_app, len_post f false, len_post g false]
    exact ar _ _
  | .or f g, ng => by
    show (post false f ++ (post false g ++ [Sym.gOr ng])).length = gates f + gates g + 1 + (gates f + gates g + 1) + 1
    rw [len_app, len_app, len_post f false, len_post g false]
    exact ar _ _

/-! ## The alphabet -/

def varSyms : Nat -> List Sym
  | 0 => []
  | n + 1 => .lV n false :: .lV n true :: varSyms n

def syms (n : Nat) : List Sym :=
  .gAnd false :: .gAnd true :: .gOr false :: .gOr true :: .lC false :: .lC true :: varSyms n

theorem len_varSyms : forall n, (varSyms n).length = n + n
  | 0 => rfl
  | n + 1 => by
    show (varSyms n).length + 1 + 1 = n + 1 + n + 1
    rw [len_varSyms n, Nat.add_right_comm n 1 n]

theorem len_syms (n : Nat) : (syms n).length = n + n + 6 := by
  show (varSyms n).length + 6 = n + n + 6
  rw [len_varSyms]

theorem mem_varSyms (i : Nat) (b : Bool) : forall n, i < n -> Sym.lV i b ∈ varSyms n
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    cases Found.Pnp115.lt_succ_cases h with
    | inl lt => exact List.Mem.tail _ (List.Mem.tail _ (mem_varSyms i b n lt))
    | inr e =>
      rw [e]
      cases b with
      | false => exact List.Mem.head _
      | true => exact List.Mem.tail _ (List.Mem.head _)

def AllIn (A w : List Sym) : Prop := forall s, s ∈ w -> s ∈ A

theorem mem_app_or {α : Type} {x : α} : forall {a b : List α}, x ∈ a ++ b -> x ∈ a \/ x ∈ b
  | [], _, h => Or.inr h
  | _ :: a, _, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact Or.inl (List.Mem.head _)
    | inr t =>
      cases mem_app_or t with
      | inl u => exact Or.inl (List.Mem.tail _ u)
      | inr u => exact Or.inr u

theorem allIn_app (A a b : List Sym) (ha : AllIn A a) (hb : AllIn A b) : AllIn A (a ++ b) := fun s hs => by
  cases mem_app_or hs with
  | inl t => exact ha s t
  | inr t => exact hb s t

theorem allIn_one (A : List Sym) (s : Sym) (h : s ∈ A) : AllIn A [s] := fun x hx => by
  cases Found.Pnp115.mem_cons_cases hx with
  | inl e => rw [e]; exact h
  | inr t => exact nomatch t

theorem post_in (n : Nat) : forall (F : Fm) (ng : Bool), VarsLt n F -> AllIn (syms n) (post ng F)
  | .var i, ng, h => allIn_one _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (mem_varSyms i ng n h)))))))
  | .cst b, ng, _ => by
    apply allIn_one
    cases nb ng b with
    | false => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    | true => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | .neg f, ng, h => post_in n f (!ng) h
  | .and f g, ng, h => allIn_app _ _ _ (post_in n f false h.1) (allIn_app _ _ _ (post_in n g false h.2)
      (allIn_one _ _ (by
        cases ng with
        | false => exact List.Mem.head _
        | true => exact List.Mem.tail _ (List.Mem.head _))))
  | .or f g, ng, h => allIn_app _ _ _ (post_in n f false h.1) (allIn_app _ _ _ (post_in n g false h.2)
      (allIn_one _ _ (by
        cases ng with
        | false => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | true => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))

/-! ## All words of a length -/

def consAll (s : Sym) : List (List Sym) -> List (List Sym)
  | [] => []
  | w :: L => (s :: w) :: consAll s L

def catAll (L : List (List Sym)) : List Sym -> List (List Sym)
  | [] => []
  | s :: A => consAll s L ++ catAll L A

def allSeq (A : List Sym) : Nat -> List (List Sym)
  | 0 => [[]]
  | k + 1 => catAll (allSeq A k) A

theorem len_consAll (s : Sym) : forall L, (consAll s L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_consAll s L)

theorem len_catAll (L : List (List Sym)) : forall A : List Sym, (catAll L A).length = A.length * L.length
  | [] => (Found.Pnp97.zero_mul' _).symm
  | _ :: A => by
    show (consAll _ L ++ catAll L A).length = (A.length + 1) * L.length
    rw [len_app, len_consAll, len_catAll L A, Nat.succ_mul, Nat.add_comm]

theorem len_allSeq (A : List Sym) : forall k, (allSeq A k).length = A.length ^ k
  | 0 => rfl
  | k + 1 => by
    show (catAll (allSeq A k) A).length = A.length ^ k * A.length
    rw [len_catAll, len_allSeq A k, Nat.mul_comm]

theorem mem_consAll (s : Sym) (w : List Sym) : forall L, w ∈ L -> (s :: w) ∈ consAll s L
  | [], h => nomatch h
  | _ :: L, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr t => exact List.Mem.tail _ (mem_consAll s w L t)

theorem mem_app_l {α : Type} {x : α} (b : List α) : forall {a : List α}, x ∈ a -> x ∈ a ++ b
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_app_l b h)

theorem mem_app_r {α : Type} {x : α} (b : List α) : forall (a : List α), x ∈ b -> x ∈ a ++ b
  | [], h => h
  | _ :: a, h => List.Mem.tail _ (mem_app_r b a h)

theorem mem_catAll (L : List (List Sym)) (s : Sym) (w : List Sym) (hw : w ∈ L) : forall A, s ∈ A -> (s :: w) ∈ catAll L A
  | [], h => nomatch h
  | t :: A, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [← e]; exact mem_app_l _ (mem_consAll s w L hw)
    | inr u => exact mem_app_r _ _ (mem_catAll L s w hw A u)

theorem mem_allSeq (A : List Sym) : forall (w : List Sym), AllIn A w -> w ∈ allSeq A w.length
  | [], _ => List.Mem.head _
  | s :: w, h => mem_catAll _ s w (mem_allSeq A w (fun x hx => h x (List.Mem.tail _ hx))) A (h s (List.Mem.head _))

end Found.Pnp192

#print axioms Found.Pnp192.nb_not
#print axioms Found.Pnp192.zipW_map
#print axioms Found.Pnp192.run_app
#print axioms Found.Pnp192.mapB_congr'
#print axioms Found.Pnp192.run_post
#print axioms Found.Pnp192.len_app
#print axioms Found.Pnp192.ar
#print axioms Found.Pnp192.len_post
#print axioms Found.Pnp192.len_varSyms
#print axioms Found.Pnp192.len_syms
#print axioms Found.Pnp192.mem_varSyms
#print axioms Found.Pnp192.mem_app_or
#print axioms Found.Pnp192.allIn_app
#print axioms Found.Pnp192.allIn_one
#print axioms Found.Pnp192.post_in
#print axioms Found.Pnp192.len_consAll
#print axioms Found.Pnp192.len_catAll
#print axioms Found.Pnp192.len_allSeq
#print axioms Found.Pnp192.mem_consAll
#print axioms Found.Pnp192.mem_app_l
#print axioms Found.Pnp192.mem_app_r
#print axioms Found.Pnp192.mem_catAll
#print axioms Found.Pnp192.mem_allSeq
