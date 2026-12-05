/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 158. found/Owf158 -- a counted move on any registers (T332L, the run laws, 4).

    * CMg c s d (6 instructions): while the counter c (holding 1^k) and the source s are
      nonempty, move one bit of s onto d;
    * cmg_run: d gets the first k bits of s (reversed) in front, s keeps the rest (Owf37.tk,
      Owf37.dp), within 4 k + 2 steps; other registers kept;
    * tk_eq: Owf141.tk = Owf37.tk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf157
import found.Owf59

namespace Found.Owf158

open Found.Pnp20 (Ins Cfg upd selR nthI run revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_push run1_jmp run1_pop_nil run1_pop_cons nsym)
open Found.Owf37 (tk dp)

def CMg (c s d : Nat) : List Ins := [.pop c 6 1 1, .pop s 6 2 4, .push d false, .jmp 0, .push d true, .jmp 0]

theorem tk_eq : forall (k : Nat) (l : List Bool), Found.Owf141.tk k l = tk k l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: l => congrArg (b :: ·) (tk_eq k l)

theorem cmg_run (prog : List Ins) (o c s d : Nat) (hf : Frag prog o (CMg c s d))
    (hcs : Nat.beq c s = false) (hcd : Nat.beq c d = false) (hsd : Nat.beq s d = false) :
    forall (k : Nat) (y : List Bool) (x : Nat -> List Bool), x c = tr k -> x s = y ->
      Exists fun N => Exists fun R => N <= 4 * k + 2 /\ Runs prog N o x (o + 6) R /\ R d = revApp (tk k y) (x d) /\
        R s = dp k y /\ (forall i, Nat.beq i c = false -> Nat.beq i s = false -> Nat.beq i d = false -> R i = x i)
  | 0, y, x, hc, hs => by
    have s0 := run1_pop_nil prog o c (o + 6) (o + 1) (o + 1) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a) x hc
    have e1 : x d = revApp (tk 0 y) (x d) := by cases y <;> rfl
    have e2 : x s = dp 0 y := by rw [hs]; cases y <;> rfl
    exact Exists.intro 1 (Exists.intro x (And.intro (Nat.le_add_left 1 _) (And.intro s0 (And.intro e1 (And.intro e2
      (fun _ _ _ _ => rfl))))))
  | k + 1, y, x, hc, hs => by
    have s0 := run1_pop_cons prog o c (o + 6) (o + 1) (o + 1) (by have a := hf 0 _ rfl; rw [Nat.add_zero] at a; exact a)
      x true (tr k) hc
    let x1 := upd x c (tr k)
    have x1s : x1 s = y := (upd_other x c s _ (nsym c s hcs)).trans hs
    cases y with
    | nil =>
      have s1 := run1_pop_nil prog (o + 1) s (o + 6) (o + 2) (o + 4) (hf 1 _ rfl) x1 x1s
      refine Exists.intro (1 + 1) (Exists.intro x1 (And.intro (Nat.le_add_left 2 _) (And.intro
        (runs_seq prog _ _ _ _ _ x x1 x1 s0 s1) (And.intro (upd_other x c d _ (nsym c d hcd)) (And.intro x1s
        (fun i a1 _ _ => upd_other x c i _ a1))))))
    | cons b y =>
      have s1 := run1_pop_cons prog (o + 1) s (o + 6) (o + 2) (o + 4) (hf 1 _ rfl) x1 b y x1s
      let x2 := upd x1 s y
      let x3 := upd x2 d (b :: x2 d)
      have s23 : Runs prog (1 + 1) (Found.Pnp70.bsel b (o + 4) (o + 2)) x2 o x3 := by
        cases b with
        | false =>
          have a := runs_seq prog _ _ _ _ _ x2 x3 x3 (run1_push prog (o + 2) d false (hf 2 _ rfl) x2)
            (run1_jmp prog (o + 3) (o + 0) (hf 3 _ rfl) x3)
          exact a
        | true =>
          have a := runs_seq prog _ _ _ _ _ x2 x3 x3 (run1_push prog (o + 4) d true (hf 4 _ rfl) x2)
            (run1_jmp prog (o + 5) (o + 0) (hf 5 _ rfl) x3)
          exact a
      have x3c : x3 c = tr k :=
        (upd_other x2 d c _ hcd).trans ((upd_other x1 s c _ hcs).trans (upd_same x c _))
      have x3s : x3 s = y := (upd_other x2 d s _ hsd).trans (upd_same x1 s y)
      have x2d : x2 d = x d :=
        (upd_other x1 s d _ (nsym s d hsd)).trans (upd_other x c d _ (nsym c d hcd))
      cases cmg_run prog o c s d hf hcs hcd hsd k y x3 x3c x3s with
      | intro N hN =>
        cases hN with
        | intro R hR =>
          refine Exists.intro (1 + 1 + (1 + 1) + N) (Exists.intro R (And.intro ?_ (And.intro
            (runs_seq prog _ _ _ _ _ x x3 R (runs_seq prog _ _ _ _ _ x x2 x3 (runs_seq prog _ _ _ _ _ x x1 x2 s0 s1) s23) hR.2.1)
            (And.intro ?_ (And.intro hR.2.2.2.1 ?_)))))
          · rw [Nat.add_comm (1 + 1 + (1 + 1)) N]
            exact Nat.add_le_add_right hR.1 4
          · rw [hR.2.2.1]
            have e3 : x3 d = b :: x d := (upd_same x2 d (b :: x2 d)).trans (congrArg (b :: ·) x2d)
            rw [e3]
            rfl
          · intro i a1 a2 a3
            rw [hR.2.2.2.2 i a1 a2 a3]
            show upd x2 d _ i = x i
            rw [upd_other x2 d i _ a3]
            exact (upd_other x1 s i y a2).trans (upd_other x c i _ a1)

end Found.Owf158

#print axioms Found.Owf158.tk_eq
#print axioms Found.Owf158.cmg_run
