/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 10. found/Pnp10 -- satisfying assignments of the tableau CNF are exactly the
  runs of the width-W machine.

  The width-W machine: cells 0..W-1 of k bits, cell W is the boundary (always false, the
  left neighbour of cell 0 and the right neighbour of cell W-1), and each step applies the
  local rule delta to the 3k neighbourhood bits. Proved:
    * an assignment satisfying the step and boundary conditions of Pnp9 equals, at every
      t <= T, j <= W, b < k, the run of the machine from its time-0 layer;
    * conversely the run from any start with a false boundary satisfies them.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only.
  CIC dependence: none.
-/
import found.Pnp9
import found.Pnp2

namespace Found.Pnp10

open Found.Pnp1 (read)
open Found.Pnp8
open Found.Pnp9

/-! ## The width-W machine -/

abbrev Conf := Nat -> Nat -> Bool

def nbC (c : Conf) (k W j : Nat) : List Bool :=
  read (c (leftIdx W j)) 0 k ++ (read (c j) 0 k ++ read (c (j + 1)) 0 k)

def gate : Bool -> Bool -> Bool
  | true, _ => false
  | false, x => x

def stepW (delta : List Bool -> Nat -> Bool) (k W : Nat) (c : Conf) : Conf :=
  fun j b => gate (Nat.beq j W) (delta (nbC c k W j) b)

def runW (delta : List Bool -> Nat -> Bool) (k W : Nat) : Nat -> Conf -> Conf
  | 0, c => c
  | t + 1, c => stepW delta k W (runW delta k W t c)

/-- The layer of an assignment at time t. -/
def sl (s : V -> Bool) (t : Nat) : Conf := fun c b => s (t, (c, b))

/-! ## Lemmas -/

theorem beq_refl : forall n : Nat, Nat.beq n n = true := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem mapv_append {α : Type} (s : α -> Bool) (B : List α) : forall A : List α,
    mapv s (A ++ B) = mapv s A ++ mapv s B := by
  intro A
  induction A with
  | nil => rfl
  | cons y A ih =>
    show s y :: mapv s (A ++ B) = s y :: (mapv s A ++ mapv s B)
    rw [ih]

theorem mapv_readV (s : V -> Bool) (t c : Nat) : forall n b0,
    mapv s (readV t c b0 n) = read (fun b => s (t, (c, b))) b0 n := by
  intro n
  induction n with
  | zero => intro b0; rfl
  | succ n ih =>
    intro b0
    show s (t, (c, b0)) :: mapv s (readV t c (b0 + 1) n) = s (t, (c, b0)) :: read (fun b => s (t, (c, b))) (b0 + 1) n
    rw [ih (b0 + 1)]

theorem mapv_nbV (s : V -> Bool) (k W t j : Nat) : mapv s (nbV k W t j) = nbC (sl s t) k W j := by
  show mapv s (readV t (leftIdx W j) 0 k ++ (readV t j 0 k ++ readV t (j + 1) 0 k)) = _
  rw [mapv_append, mapv_append, mapv_readV, mapv_readV, mapv_readV]
  rfl

theorem read_ext_lt (f g : Nat -> Bool) : forall n b0,
    (forall i, i < b0 + n -> f i = g i) -> read f b0 n = read g b0 n := by
  intro n
  induction n with
  | zero => intro b0 _; rfl
  | succ n ih =>
    intro b0 h
    show f b0 :: read f (b0 + 1) n = g b0 :: read g (b0 + 1) n
    have h0 : f b0 = g b0 := h b0 (Nat.lt_succ_of_le (Nat.le_add_right b0 n))
    have h1 : read f (b0 + 1) n = read g (b0 + 1) n := ih (b0 + 1) (fun i hi =>
      h i ((congrArg (fun m => i < m) (Nat.add_right_comm b0 1 n)).mp hi))
    rw [h0, h1]

theorem read_ext_k (f g : Nat -> Bool) (k : Nat) (h : forall i, i < k -> f i = g i) :
    read f 0 k = read g 0 k :=
  read_ext_lt f g k 0 (fun i hi => h i ((congrArg (fun m => i < m) (Nat.zero_add k)).mp hi))

theorem leftIdx_lt (W : Nat) : forall j, j < W -> leftIdx W j < W + 1
  | 0, _ => Nat.lt_succ_self W
  | _ + 1, hj => Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hj)

theorem nbC_ext (x y : Conf) (k W j : Nat) (hj : j < W)
    (h : forall c, c < W + 1 -> forall b, b < k -> x c b = y c b) : nbC x k W j = nbC y k W j := by
  show read (x (leftIdx W j)) 0 k ++ (read (x j) 0 k ++ read (x (j + 1)) 0 k) =
    read (y (leftIdx W j)) 0 k ++ (read (y j) 0 k ++ read (y (j + 1)) 0 k)
  rw [read_ext_k _ _ k (h _ (leftIdx_lt W j hj)), read_ext_k _ _ k (h j (Nat.lt_succ_of_lt hj)),
      read_ext_k _ _ k (h (j + 1) (Nat.succ_lt_succ hj))]

/-! ## Satisfying assignments are runs -/

theorem sat_is_run (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat)
    (hs : Steps s delta k W T) (hb : Bound s k W T) :
    forall t, t < T + 1 -> forall j, j < W + 1 -> forall b, b < k ->
      s (t, (j, b)) = runW delta k W t (sl s 0) j b := by
  intro t
  induction t with
  | zero => intro _ j _ b _; rfl
  | succ t ih =>
    intro ht j hj b hbk
    have ht' : t < T := Nat.lt_of_succ_lt_succ ht
    show s (t + 1, (j, b)) = gate (Nat.beq j W) (delta (nbC (runW delta k W t (sl s 0)) k W j) b)
    exact Or.elim (lt_succ_cases j W hj)
      (fun hjW => by
        rw [Found.Pnp2.beq_false_of_ne j W (Nat.ne_of_lt hjW), hs t ht' j hjW b hbk, mapv_nbV,
            nbC_ext (sl s t) (runW delta k W t (sl s 0)) k W j hjW
              (fun c hc b' hb' => ih (Nat.lt_succ_of_lt ht') c hc b' hb')]
        rfl)
      (fun e => by
        rw [e, beq_refl W]
        exact hb (t + 1) ht b hbk)

/-! ## Runs are satisfying assignments -/

/-- The assignment of a run. -/
def ofRun (delta : List Bool -> Nat -> Bool) (k W : Nat) (c0 : Conf) : V -> Bool :=
  fun v => runW delta k W v.1 c0 v.2.1 v.2.2

theorem run_steps (delta : List Bool -> Nat -> Bool) (k W T : Nat) (c0 : Conf) :
    Steps (ofRun delta k W c0) delta k W T := by
  intro t _ j hj b _
  show gate (Nat.beq j W) (delta (nbC (runW delta k W t c0) k W j) b) =
    delta (mapv (ofRun delta k W c0) (nbV k W t j)) b
  rw [Found.Pnp2.beq_false_of_ne j W (Nat.ne_of_lt hj), mapv_nbV]
  rfl

theorem run_bound (delta : List Bool -> Nat -> Bool) (k W T : Nat) (c0 : Conf)
    (h0 : forall b, b < k -> c0 W b = false) : Bound (ofRun delta k W c0) k W T := by
  intro t _ b hb
  cases t with
  | zero => exact h0 b hb
  | succ t =>
    show gate (Nat.beq W W) (delta (nbC (runW delta k W t c0) k W W) b) = false
    rw [beq_refl W]
    rfl

end Found.Pnp10

#print axioms Found.Pnp10.beq_refl
#print axioms Found.Pnp10.mapv_append
#print axioms Found.Pnp10.mapv_readV
#print axioms Found.Pnp10.mapv_nbV
#print axioms Found.Pnp10.read_ext_lt
#print axioms Found.Pnp10.read_ext_k
#print axioms Found.Pnp10.leftIdx_lt
#print axioms Found.Pnp10.nbC_ext
#print axioms Found.Pnp10.sat_is_run
#print axioms Found.Pnp10.run_steps
#print axioms Found.Pnp10.run_bound
