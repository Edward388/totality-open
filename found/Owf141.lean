/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 141. found/Owf141 -- locality of register-machine runs (T332L, the
  rearrangement laws, 3).

  A run of t steps pops register 13 at most t times, and every other register starts empty
  and only receives constant pushes, so the run sees only the first t + 1 input bits:
    * tk_down: prefixes of length k + 1 agree => prefixes of length k agree;
    * Rel k c d: same pc, same registers except 13, and the same first k bits on 13;
    * step_rel, run_rel: one step (t steps) uses up one (t) of the k bits;
    * res_local: tk (t + 1) x = tk (t + 1) x' -> resRM I t x = resRM I t x';
    * frun_local, acc_local: the same for staged programs (output bit; the full output
      when the program has a stage).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf140

namespace Found.Owf141

open Found.Pnp20 (Ins Cfg upd selR nthI run step exec popTo)
open Found.Pnp59 (inpR)
open Found.Owf4 (resRM)
open Found.Owf124 (pick succ_add')
open Found.Owf125 (frun RMF)

/-- The first n bits. -/
def tk : Nat -> List Bool -> List Bool
  | 0, [] => []
  | 0, _ :: _ => []
  | _ + 1, [] => []
  | n + 1, b :: l => b :: tk n l

def hdB : List Bool -> Bool
  | [] => false
  | b :: _ => b

def tlB : List Bool -> List Bool
  | [] => []
  | _ :: l => l

theorem tk_down : forall (k : Nat) (l l' : List Bool), tk (k + 1) l = tk (k + 1) l' -> tk k l = tk k l'
  | 0, [], [], _ => rfl
  | 0, [], _ :: _, _ => rfl
  | 0, _ :: _, [], _ => rfl
  | 0, _ :: _, _ :: _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by cases h
  | _ + 1, _ :: _, [], h => by cases h
  | k + 1, a :: l, b :: l', h => by
    have h' : a :: tk (k + 1) l = b :: tk (k + 1) l' := h
    have eab : a = b := congrArg hdB h'
    have e2 : tk (k + 1) l = tk (k + 1) l' := congrArg tlB h'
    show a :: tk k l = b :: tk k l'
    rw [eab, tk_down k l l' e2]

structure Rel (k : Nat) (c d : Cfg) : Prop where
  pc : c.pc = d.pc
  oth : forall i, Nat.beq i 13 = false -> c.regs i = d.regs i
  r13 : tk k (c.regs 13) = tk k (d.regs 13)

theorem upd_rel (k : Nat) (x y : Nat -> List Bool) (ho : forall i, Nat.beq i 13 = false -> x i = y i)
    (r : Nat) (v w : List Bool) (hv : Nat.beq r 13 = false -> v = w) (h13 : Nat.beq r 13 = true -> tk k v = tk k w)
    (hx : Nat.beq r 13 = false -> tk k (x 13) = tk k (y 13)) :
    (forall i, Nat.beq i 13 = false -> upd x r v i = upd y r w i) /\ tk k (upd x r v 13) = tk k (upd y r w 13) := by
  refine And.intro (fun i hi => ?_) ?_
  · show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) w (y i)
    cases e : Nat.beq i r with
    | true =>
      have eir : i = r := Found.Pnp2.beq_eq i r e
      rw [eir] at hi
      exact hv hi
    | false => exact ho i hi
  · show tk k (selR (Nat.beq 13 r) v (x 13)) = tk k (selR (Nat.beq 13 r) w (y 13))
    cases e : Nat.beq 13 r with
    | true =>
      have er : 13 = r := Found.Pnp2.beq_eq 13 r e
      rw [← er] at h13
      exact h13 rfl
    | false =>
      exact hx (Found.Pnp70.nsym 13 r e)

theorem step_rel (p : List Ins) (k : Nat) (c d : Cfg) (h : Rel (k + 1) c d) : Rel k (step p c) (step p d) := by
  cases c with
  | mk pc x =>
    cases d with
    | mk pd y =>
      have e : pc = pd := h.pc
      subst e
      have ho : forall i, Nat.beq i 13 = false -> x i = y i := h.oth
      have h1 : tk (k + 1) (x 13) = tk (k + 1) (y 13) := h.r13
      have hk : tk k (x 13) = tk k (y 13) := tk_down k _ _ h1
      show Rel k (exec (Cfg.mk pc x) (nthI p pc)) (exec (Cfg.mk pc y) (nthI p pc))
      cases nthI p pc with
      | none => exact Rel.mk rfl ho hk
      | some ins =>
        cases ins with
        | push r b =>
          have u := upd_rel k x y ho r (b :: x r) (b :: y r)
            (fun hr => by rw [ho r hr])
            (fun hr => by
              have er : r = 13 := Found.Pnp2.beq_eq r 13 hr
              rw [er]
              cases k with
              | zero => rfl
              | succ k =>
                show b :: tk k (x 13) = b :: tk k (y 13)
                rw [tk_down k _ _ hk])
            (fun _ => hk)
          exact Rel.mk rfl u.1 u.2
        | pop r e0 z o =>
          show Rel k (popTo (Cfg.mk pc x) r e0 z o (x r)) (popTo (Cfg.mk pc y) r e0 z o (y r))
          cases hr : Nat.beq r 13 with
          | false =>
            rw [ho r hr]
            cases y r with
            | nil => exact Rel.mk rfl ho hk
            | cons b t =>
              have u := upd_rel k x y ho r t t (fun _ => rfl) (fun h' => Bool.noConfusion (hr.symm.trans h')) (fun _ => hk)
              cases b with
              | false => exact Rel.mk rfl u.1 u.2
              | true => exact Rel.mk rfl u.1 u.2
          | true =>
            have er : r = 13 := Found.Pnp2.beq_eq r 13 hr
            rw [er]
            cases ex : x 13 with
            | nil =>
              cases ey : y 13 with
              | nil => exact Rel.mk rfl ho (by show tk k (x 13) = tk k (y 13); rw [ex, ey])
              | cons b t => rw [ex, ey] at h1; cases h1
            | cons a s =>
              cases ey : y 13 with
              | nil => rw [ex, ey] at h1; cases h1
              | cons b t =>
                rw [ex, ey] at h1
                have h1' : a :: tk k s = b :: tk k t := h1
                have eab : a = b := congrArg hdB h1'
                have u2 : tk k s = tk k t := congrArg tlB h1'
                subst eab
                have u := upd_rel k x y ho 13 s t (fun h' => Bool.noConfusion (show true = false from h'))
                  (fun _ => u2) (fun h' => Bool.noConfusion (show true = false from h'))
                cases a with
                | false =>
                  refine Rel.mk rfl u.1 ?_
                  show tk k (upd x 13 s 13) = tk k (upd y 13 t 13)
                  rw [Found.Pnp20.upd_same, Found.Pnp20.upd_same]
                  exact u2
                | true =>
                  refine Rel.mk rfl u.1 ?_
                  show tk k (upd x 13 s 13) = tk k (upd y 13 t 13)
                  rw [Found.Pnp20.upd_same, Found.Pnp20.upd_same]
                  exact u2
        | jmp l => exact Rel.mk rfl ho hk

theorem run_rel (p : List Ins) : forall (t k : Nat) (c d : Cfg), Rel (t + k) c d -> Rel k (run p t c) (run p t d)
  | 0, k, c, d, h => by rw [Nat.zero_add] at h; exact h
  | t + 1, k, c, d, h => by
    rw [succ_add'] at h
    exact run_rel p t k (step p c) (step p d) (step_rel p (t + k) c d h)

theorem res_local (I : List Ins) (t : Nat) (x x' : List Bool) (h : tk (t + 1) x = tk (t + 1) x') :
    resRM I t x = resRM I t x' := by
  have r0 : Rel (t + 1) (Cfg.mk 0 (inpR x)) (Cfg.mk 0 (inpR x')) := by
    refine Rel.mk rfl (fun i hi => ?_) h
    show selR (Nat.beq i 13) x [] = selR (Nat.beq i 13) x' []
    rw [hi]
    rfl
  have r1 := run_rel I t 1 _ _ r0
  show Found.Owf4.selOL (Nat.beq (run I t (Cfg.mk 0 (inpR x))).pc I.length) (some ((run I t (Cfg.mk 0 (inpR x))).regs 16)) none =
    Found.Owf4.selOL (Nat.beq (run I t (Cfg.mk 0 (inpR x'))).pc I.length) (some ((run I t (Cfg.mk 0 (inpR x'))).regs 16)) none
  rw [r1.pc, r1.oth 16 rfl]

theorem frun_local (I : List Ins) (ps : List (List Ins)) (t : Nat) (x x' : List Bool) (h : tk (t + 1) x = tk (t + 1) x') :
    frun (I :: ps) t x = frun (I :: ps) t x' := by
  show pick (resRM I t x) (frun ps t) none = pick (resRM I t x') (frun ps t) none
  rw [res_local I t x x' h]

theorem acc_local (D : List (List Ins)) (t : Nat) (x x' : List Bool) (h : tk (t + 1) x = tk (t + 1) x') :
    Found.Owf3.acc RMF D t x = Found.Owf3.acc RMF D t x' := by
  cases D with
  | nil =>
    show Found.Owf3.bitOut (some x) = Found.Owf3.bitOut (some x')
    cases x with
    | nil =>
      cases x' with
      | nil => rfl
      | cons b l => cases h
    | cons a l =>
      cases x' with
      | nil => cases h
      | cons b l' =>
        have h' : a :: tk t l = b :: tk t l' := h
        have eab : a = b := congrArg hdB h'
        show a = b
        exact eab
  | cons I ps =>
    show Found.Owf3.bitOut (frun (I :: ps) t x) = Found.Owf3.bitOut (frun (I :: ps) t x')
    rw [frun_local I ps t x x' h]

end Found.Owf141

#print axioms Found.Owf141.tk_down
#print axioms Found.Owf141.upd_rel
#print axioms Found.Owf141.step_rel
#print axioms Found.Owf141.run_rel
#print axioms Found.Owf141.res_local
#print axioms Found.Owf141.frun_local
#print axioms Found.Owf141.acc_local
