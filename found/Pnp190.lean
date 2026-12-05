/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 190. found/Pnp190 -- the parity of all vertices, and fixing all vertices but one
  (Tseitin tools).

    * xorU f m: exclusive or of f 0, ..., f (m - 1); xorU_bx, xorU_and, xorU_hit;
    * InV E m: all ends of edges are below m; handshake: on a loop-free graph the parities of
      all vertices add up to false;
    * viol E chi a u: vertex u is violated (its parity differs from the charge chi u);
      unsat_odd: with odd total charge some vertex is violated;
    * Conn E m t: every vertex below m has a walk to t; fix_all_but: then some assignment
      violates no vertex below m except possibly t.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp189

namespace Found.Pnp190

open Found.Pnp189 (bx bx_comm bx_assoc bx_and bx_self bx_false bx_swap4 Edges incB parL par_lin edgeAt
  Walk indW NoLoop par_walk inc_pair beq_ne)

def xorU (f : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | m + 1 => bx (xorU f m) (f m)

theorem xorU_bx (f g : Nat -> Bool) : forall m, xorU (fun u => bx (f u) (g u)) m = bx (xorU f m) (xorU g m)
  | 0 => rfl
  | m + 1 => by
    show bx (xorU (fun u => bx (f u) (g u)) m) (bx (f m) (g m)) = bx (bx (xorU f m) (f m)) (bx (xorU g m) (g m))
    rw [xorU_bx f g m, bx_swap4]

theorem xorU_and (c : Bool) (f : Nat -> Bool) : forall m, xorU (fun u => c && f u) m = (c && xorU f m)
  | 0 => by cases c <;> rfl
  | m + 1 => by
    show bx (xorU (fun u => c && f u) m) (c && f m) = (c && bx (xorU f m) (f m))
    rw [xorU_and c f m]
    cases c <;> cases xorU f m <;> cases f m <;> rfl

theorem xorU_false : forall m, xorU (fun _ => false) m = false
  | 0 => rfl
  | m + 1 => by
    show bx (xorU (fun _ => false) m) false = false
    rw [xorU_false m]
    rfl

theorem xorU_hit (x : Nat) : forall m, x < m -> xorU (fun u => Nat.beq x u) m = true
  | 0, h => absurd h (Nat.not_lt_zero x)
  | m + 1, h => by
    show bx (xorU (fun u => Nat.beq x u) m) (Nat.beq x m) = true
    cases Nat.lt_or_ge x m with
    | inl lt =>
      rw [xorU_hit x m lt, beq_ne x m (Nat.ne_of_lt lt)]
      rfl
    | inr ge =>
      have e : x = m := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      have z : xorU (fun u => Nat.beq x u) m = false := xorU_miss x m (Nat.le_of_eq e.symm)
      rw [z, e, Found.Pnp62.beq_refl]
      rfl
where
  xorU_miss (x : Nat) : forall m, m <= x -> xorU (fun u => Nat.beq x u) m = false
    | 0, _ => rfl
    | m + 1, h => by
      show bx (xorU (fun u => Nat.beq x u) m) (Nat.beq x m) = false
      rw [xorU_miss x m (Nat.le_of_succ_le h), beq_ne x m (fun t => Nat.lt_irrefl m (t ▸ h))]
      rfl

def InV (E : Edges) (m : Nat) : Prop := forall j x y, edgeAt E j = some (x, y) -> x < m /\ y < m

theorem xorU_congr (f g : Nat -> Bool) (h : forall u, f u = g u) : forall m, xorU f m = xorU g m
  | 0 => rfl
  | m + 1 => by
    show bx (xorU f m) (f m) = bx (xorU g m) (g m)
    rw [xorU_congr f g h m, h m]

theorem handshake_aux (a : Nat -> Bool) (m : Nat) : forall (E : Edges) (k : Nat), NoLoop E -> InV E m ->
    xorU (fun u => parL a u k E) m = false
  | [], _, _, _ => xorU_false m
  | e :: E, k, hl, hv => by
    show xorU (fun u => bx (a k && incB u e) (parL a u (k + 1) E)) m = false
    rw [xorU_bx, xorU_and]
    have hl' : NoLoop E := fun j x y h => hl (j + 1) x y h
    have hv' : InV E m := fun j x y h => hv (j + 1) x y h
    rw [handshake_aux a m E (k + 1) hl' hv']
    cases e with
    | mk x y =>
      have h0 : edgeAt ((x, y) :: E) 0 = some (x, y) := rfl
      have ne := hl 0 x y h0
      have bd := hv 0 x y h0
      have t : xorU (fun u => incB u (x, y)) m = false := by
        rw [xorU_congr _ (fun u => bx (Nat.beq x u) (Nat.beq y u)) (fun u => inc_pair u x y ne) m,
          xorU_bx, xorU_hit x m bd.1, xorU_hit y m bd.2]
        rfl
      rw [t]
      cases a k <;> rfl

/-- The parities of all vertices add up to false. -/
theorem handshake (a : Nat -> Bool) (m : Nat) (E : Edges) (hl : NoLoop E) (hv : InV E m) :
    xorU (fun u => parL a u 0 E) m = false :=
  handshake_aux a m E 0 hl hv

def viol (E : Edges) (chi : Nat -> Bool) (a : Nat -> Bool) (u : Nat) : Bool := bx (parL a u 0 E) (chi u)

theorem xorU_all_false (f : Nat -> Bool) : forall m, (forall u, u < m -> f u = false) -> xorU f m = false
  | 0, _ => rfl
  | m + 1, h => by
    show bx (xorU f m) (f m) = false
    rw [xorU_all_false f m (fun u hu => h u (Nat.lt_succ_of_lt hu)), h m (Nat.lt_succ_self m)]
    rfl

/-- With odd total charge some vertex is violated. -/
theorem unsat_odd (E : Edges) (m : Nat) (hl : NoLoop E) (hv : InV E m) (chi : Nat -> Bool)
    (hodd : xorU chi m = true) (a : Nat -> Bool) (hall : forall u, u < m -> viol E chi a u = false) : False := by
  have t : xorU (viol E chi a) m = true := by
    show xorU (fun u => bx (parL a u 0 E) (chi u)) m = true
    rw [xorU_bx, handshake a m E hl hv, hodd]
    rfl
  rw [xorU_all_false _ m hall] at t
  exact Bool.noConfusion t

def Conn (E : Edges) (m t : Nat) : Prop := forall u, u < m -> Exists fun js => Walk E u js t

theorem bx3 (p w c : Bool) : bx (bx p w) c = bx (bx p c) w := by
  cases p <;> cases w <;> cases c <;> rfl

theorem viol_flip (E : Edges) (hl : NoLoop E) (chi a : Nat -> Bool) (c t : Nat) (js : List Nat) (w : Walk E c js t) (u : Nat) :
    viol E chi (fun i => bx (a i) (indW js i)) u = bx (viol E chi a u) (bx (Nat.beq c u) (Nat.beq t u)) := by
  show bx (parL (fun i => bx (a i) (indW js i)) u 0 E) (chi u) = bx (bx (parL a u 0 E) (chi u)) _
  rw [par_lin, par_walk E hl u c js t w]
  exact bx3 _ _ _

/-- On a connected graph every vertex but t can be satisfied. -/
theorem fix_all_but (E : Edges) (m t : Nat) (hl : NoLoop E) (hc : Conn E m t) (chi : Nat -> Bool) :
    forall c, c <= m -> Exists fun a : Nat -> Bool => forall u, u < c -> Not (u = t) -> viol E chi a u = false
  | 0, _ => Exists.intro (fun _ => false) (fun u hu _ => absurd hu (Nat.not_lt_zero u))
  | c + 1, hcm => by
    cases fix_all_but E m t hl hc chi c (Nat.le_of_succ_le hcm) with
    | intro a ha =>
      cases ev : viol E chi a c with
      | false =>
        refine Exists.intro a (fun u hu hut => ?_)
        cases Found.Pnp115.lt_succ_cases hu with
        | inl lt => exact ha u lt hut
        | inr e => rw [e]; exact ev
      | true =>
        cases Nat.decEq c t with
        | isTrue ect =>
          refine Exists.intro a (fun u hu hut => ?_)
          cases Found.Pnp115.lt_succ_cases hu with
          | inl lt => exact ha u lt hut
          | inr e => exact absurd (e.trans ect) hut
        | isFalse nct =>
          cases hc c hcm with
          | intro js w =>
            refine Exists.intro (fun i => bx (a i) (indW js i)) (fun u hu hut => ?_)
            rw [viol_flip E hl chi a c t js w u, beq_ne t u (fun e => hut e.symm)]
            cases Found.Pnp115.lt_succ_cases hu with
            | inl lt =>
              rw [ha u lt hut, beq_ne c u (fun e => Nat.lt_irrefl u (e ▸ lt))]
              rfl
            | inr e =>
              rw [e, ev, Found.Pnp62.beq_refl]
              rfl

end Found.Pnp190

#print axioms Found.Pnp190.xorU_bx
#print axioms Found.Pnp190.xorU_and
#print axioms Found.Pnp190.xorU_false
#print axioms Found.Pnp190.xorU_hit
#print axioms Found.Pnp190.xorU_congr
#print axioms Found.Pnp190.handshake_aux
#print axioms Found.Pnp190.handshake
#print axioms Found.Pnp190.xorU_all_false
#print axioms Found.Pnp190.unsat_odd
#print axioms Found.Pnp190.bx3
#print axioms Found.Pnp190.viol_flip
#print axioms Found.Pnp190.fix_all_but
