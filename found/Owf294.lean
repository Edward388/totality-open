/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 294. found/Owf294 -- bad strings against failures on uniform padded descriptions
  (T332L, Liu--Pass backward, 3).

  The one-way function candidate reads a length l <= N and a string P of length N and runs U on
  the first l bits of P.  Counting a failure of the inverter on d of length l is at most counting
  it on every P of length N that starts with d:
    * pad_le: #{u in {0,1}^l : g u} <= #{P in {0,1}^(l + r) : g (tk l P)};
    * sumT N m: sum over l < m of #{P in {0,1}^N : fail l (tk l P)};
    * sumF_le: sumF m <= sumT N m for m <= N + 1;
    * bad_uniform: #{x in {0,1}^n : bad x} <= sumT N (N + 1), the failures of the inverter
      over all (l, P) with l <= N and |P| = N.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf293

namespace Found.Owf294

open Found.Pnp8 (allBits)
open Found.Pnp23 (tr)
open Found.Owf1 (count)
open Found.Owf2 (count_le_one image_count count_mono and_left and_right)
open Found.Owf3 (beq_self and_true' count_ext_len)
open Found.Owf37 (tk)
open Found.Owf292 (fail bad sumF bad_count)

theorem pad_le (g : List Bool -> Bool) (l r : Nat) :
    count g (allBits l) <= count (fun P => g (tk l P)) (allBits (l + r)) := by
  have e : count g (allBits l) = count (fun u => g u && Nat.beq u.length l) (allBits l) :=
    count_ext_len l _ _ (fun x hx => by rw [hx, beq_self, and_true'])
  have h2 := image_count (tk l) (fun u => g u && Nat.beq u.length l) (l + r) (allBits l)
    (fun v => count_le_one l v)
    (fun u hu => by
      have hl : u.length = l := Found.Pnp2.beq_eq _ _ (and_right hu)
      refine Exists.intro (u ++ tr r) (And.intro ?_ (Found.Owf44.tk_app' l u (tr r) hl))
      rw [Found.Owf13.len_app', hl, Found.Owf147.tr_len])
  have h3 := count_mono (fun s => g (tk l s) && Nat.beq (tk l s).length l) (fun P => g (tk l P))
    (fun s hs => and_left hs) (allBits (l + r))
  rw [e]
  exact Nat.le_trans h2 h3

section
variable (R : List Bool -> Option (List Bool)) (inv : Nat -> List Bool -> Option (List Bool))

def sumT (N : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => sumT N m + count (fun P => fail R inv m (tk m P)) (allBits N)

theorem sumF_le (N : Nat) : forall m, m <= N + 1 -> sumF R inv m <= sumT R inv N m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    have hm : m <= N := Nat.le_of_succ_le_succ h
    have ⟨r, hr⟩ := Found.Owf10.exists_add m N hm
    have p := pad_le (fail R inv m) m r
    rw [hr] at p
    exact Nat.add_le_add (sumF_le N m (Nat.le_trans hm (Nat.le_succ N))) p

theorem bad_uniform (N n : Nat) :
    count (bad R N inv) (allBits n) <= sumT R inv N (N + 1) :=
  Nat.le_trans (bad_count R N inv n) (sumF_le R inv N (N + 1) (Nat.le_refl _))

end

end Found.Owf294

#print axioms Found.Owf294.pad_le
#print axioms Found.Owf294.sumF_le
#print axioms Found.Owf294.bad_uniform
