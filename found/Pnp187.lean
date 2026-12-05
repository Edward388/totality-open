/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 187. found/Pnp187 -- variables of the 3-CNF pigeonhole formula and the
  assignment of a placement of pigeons (tools for a width lower bound).

    * dec c v: block and offset of v for blocks of size c + 1 (structural recursion);
      dec_blk: dec c (i * (c + 1) + r) = (i, r) for r <= c;
    * vx n i j = i (2n+1) + j (pigeon i in hole j), vy n i j = i (2n+1) + n + j (pigeon i not in
      a hole below j); own n v: the pigeon of v; own_x, own_y;
    * sg n mu: the assignment of a placement mu (x_ij = [mu i = j], y_ij = [j <= mu i]); it
      depends only on mu at the owner (sg_congr); sg_x, sg_y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp186

namespace Found.Pnp187

def step (c : Nat) (p : Nat × Nat) : Nat × Nat := cond (Nat.beq p.2 c) (p.1 + 1, 0) (p.1, p.2 + 1)

def dec (c : Nat) : Nat -> Nat × Nat
  | 0 => (0, 0)
  | v + 1 => step c (dec c v)

theorem beq_lt (r c : Nat) (h : r < c) : Nat.beq r c = false := by
  cases e : Nat.beq r c with
  | false => rfl
  | true =>
    rw [Found.Pnp2.beq_eq r c e] at h
    exact absurd h (Nat.lt_irrefl c)

theorem dec_off (c i x : Nat) (hx : dec c x = (i, 0)) : forall r, r <= c -> dec c (x + r) = (i, r)
  | 0, _ => hx
  | r + 1, h => by
    show step c (dec c (x + r)) = (i, r + 1)
    rw [dec_off c i x hx r (Nat.le_of_succ_le h)]
    show cond (Nat.beq r c) (i + 1, 0) (i, r + 1) = (i, r + 1)
    rw [beq_lt r c h]
    rfl

theorem dec_start (c : Nat) : forall i, dec c (i * (c + 1)) = (i, 0)
  | 0 => by
    rw [Found.Pnp97.zero_mul']
    rfl
  | i + 1 => by
    rw [Nat.succ_mul]
    show step c (dec c (i * (c + 1) + c)) = (i + 1, 0)
    rw [dec_off c i _ (dec_start c i) c (Nat.le_refl c)]
    show cond (Nat.beq c c) (i + 1, 0) (i, c + 1) = (i + 1, 0)
    rw [Found.Pnp62.beq_refl]
    rfl

theorem dec_blk (c i r : Nat) (h : r <= c) : dec c (i * (c + 1) + r) = (i, r) :=
  dec_off c i _ (dec_start c i) r h

def vx (n i j : Nat) : Nat := i * (n + n + 1) + j

def vy (n i j : Nat) : Nat := i * (n + n + 1) + (n + j)

def own (n v : Nat) : Nat := (dec (n + n) v).1

def sg (n : Nat) (mu : Nat -> Nat) (v : Nat) : Bool :=
  cond (Nat.blt (dec (n + n) v).2 n) (Nat.beq (mu (dec (n + n) v).1) (dec (n + n) v).2)
    (Nat.ble (dec (n + n) v).2 (n + mu (dec (n + n) v).1))

theorem dec_x (n i j : Nat) (hj : j < n) : dec (n + n) (vx n i j) = (i, j) :=
  dec_blk (n + n) i j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_left n n))

theorem dec_y (n i j : Nat) (hj : j <= n) : dec (n + n) (vy n i j) = (i, n + j) :=
  dec_blk (n + n) i (n + j) (Nat.add_le_add_left hj n)

theorem own_x (n i j : Nat) (hj : j < n) : own n (vx n i j) = i := by
  show (dec (n + n) (vx n i j)).1 = i
  rw [dec_x n i j hj]

theorem own_y (n i j : Nat) (hj : j <= n) : own n (vy n i j) = i := by
  show (dec (n + n) (vy n i j)).1 = i
  rw [dec_y n i j hj]

theorem sg_x (n : Nat) (mu : Nat -> Nat) (i j : Nat) (hj : j < n) : sg n mu (vx n i j) = Nat.beq (mu i) j := by
  unfold sg
  rw [dec_x n i j hj]
  show cond (Nat.blt j n) (Nat.beq (mu i) j) (Nat.ble j (n + mu i)) = Nat.beq (mu i) j
  rw [show Nat.blt j n = true from Nat.ble_eq_true_of_le hj]
  rfl

theorem blt_false (a n : Nat) : Nat.blt (n + a) n = false := by
  cases e : Nat.blt (n + a) n with
  | false => rfl
  | true =>
    have t : n + a + 1 <= n := Nat.le_of_ble_eq_true e
    exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n a)) t) (Nat.not_succ_le_self n)

theorem sg_y (n : Nat) (mu : Nat -> Nat) (i j : Nat) (hj : j <= n) :
    sg n mu (vy n i j) = Nat.ble (n + j) (n + mu i) := by
  unfold sg
  rw [dec_y n i j hj]
  show cond (Nat.blt (n + j) n) (Nat.beq (mu i) (n + j)) (Nat.ble (n + j) (n + mu i)) = Nat.ble (n + j) (n + mu i)
  rw [blt_false j n]
  rfl

theorem sg_congr (n : Nat) (mu mu' : Nat -> Nat) (v : Nat) (h : mu (own n v) = mu' (own n v)) :
    sg n mu v = sg n mu' v := by
  unfold sg
  have h' : mu (dec (n + n) v).1 = mu' (dec (n + n) v).1 := h
  rw [h']

end Found.Pnp187

#print axioms Found.Pnp187.beq_lt
#print axioms Found.Pnp187.dec_off
#print axioms Found.Pnp187.dec_start
#print axioms Found.Pnp187.dec_blk
#print axioms Found.Pnp187.dec_x
#print axioms Found.Pnp187.dec_y
#print axioms Found.Pnp187.own_x
#print axioms Found.Pnp187.own_y
#print axioms Found.Pnp187.sg_x
#print axioms Found.Pnp187.blt_false
#print axioms Found.Pnp187.sg_y
#print axioms Found.Pnp187.sg_congr
