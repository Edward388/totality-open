/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 15. found/Owf15 -- reading a preimage of one block off an inverted tuple
  (Yao's amplification).

    * Fimg_split: for every z, Fimg (i + k) z = Fimg i z ++ Fimg k (drop (n i) z);
    * len_Fimg: if f maps n-bit strings to l-bit strings and |z| >= n m, Fimg m z has length m l;
    * app_cancel: a ++ b = a' ++ b' with |a| = |a'| gives a = a' and b = b';
    * extract: if f is length-regular on n-bit strings, |r| = n i, |x| = n, and z of
      length n (i + (1 + j)) satisfies Fimg z = Fimg (r ++ (x ++ w)), then f (blk n i z) = f x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf14

namespace Found.Owf15

open Found.Owf10 (mul_comm')
open Found.Owf13 (Fimg Fimg_app len_app' len_drop)
open Found.Owf14 (blk drop_drop')

theorem Fimg_split (n : Nat) (f : List Bool -> List Bool) (k : Nat) : forall (i : Nat) (z : List Bool),
    Fimg n f (i + k) z = Fimg n f i z ++ Fimg n f k (List.drop (n * i) z)
  | 0, z => by rw [Nat.zero_add]; rfl
  | i + 1, z => by
    rw [Nat.succ_add]
    show f (List.take n z) ++ Fimg n f (i + k) (List.drop n z) =
      (f (List.take n z) ++ Fimg n f i (List.drop n z)) ++ Fimg n f k (List.drop (n * i + n) z)
    rw [Fimg_split n f k i (List.drop n z), drop_drop', Found.Owf13.app_assoc', Nat.add_comm n (n * i)]

theorem len_take_le : forall (k : Nat) (z : List Bool), k <= z.length -> (List.take k z).length = k
  | 0, _, _ => rfl
  | k + 1, [], h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, _ :: z, h => congrArg Nat.succ (len_take_le k z (Nat.le_of_succ_le_succ h))

theorem len_Fimg (n l : Nat) (f : List Bool -> List Bool) (hf : forall u, u.length = n -> (f u).length = l) :
    forall (m : Nat) (z : List Bool), n * m <= z.length -> (Fimg n f m z).length = m * l
  | 0, _, _ => (Nat.zero_mul l).symm
  | m + 1, z, h => by
    have hn : n <= z.length := Nat.le_trans (Nat.le_add_left n (n * m)) h
    have hd : n * m <= (List.drop n z).length := by
      cases Found.Owf10.exists_add _ _ hn with
      | intro d hd' =>
        rw [len_drop n z d hd'.symm]
        have t : n * m + n <= n + d := by rw [hd']; exact h
        rw [Nat.add_comm (n * m) n] at t
        exact Found.Owf3.add_cancel_le n _ _ t
    show (f (List.take n z) ++ Fimg n f m (List.drop n z)).length = (m + 1) * l
    rw [len_app', hf _ (len_take_le n z hn), len_Fimg n l f hf m _ hd, Found.Owf3.add_mul', Nat.one_mul,
      Nat.add_comm]

theorem app_cancel : forall (a a' b b' : List Bool), a.length = a'.length -> a ++ b = a' ++ b' -> a = a' /\ b = b'
  | [], [], _, _, _, h => And.intro rfl h
  | [], _ :: _, _, _, hl, _ => absurd hl (fun e => Nat.noConfusion e)
  | _ :: _, [], _, _, hl, _ => absurd hl (fun e => Nat.noConfusion e)
  | x :: a, y :: a', b, b', hl, h => by
    have hxy : x = y := List.head_eq_of_cons_eq h
    have ht : a ++ b = a' ++ b' := List.tail_eq_of_cons_eq h
    have r := app_cancel a a' b b' (Nat.succ.inj hl) ht
    rw [hxy, r.1]
    exact And.intro rfl r.2

theorem extract (n l : Nat) (f : List Bool -> List Bool) (hf : forall u, u.length = n -> (f u).length = l)
    (i j : Nat) (r x w z : List Bool) (hr : r.length = n * i) (hx : x.length = n)
    (hz : z.length = n * (i + (1 + j)))
    (he : Fimg n f (i + (1 + j)) z = Fimg n f (i + (1 + j)) (r ++ (x ++ w))) : f (blk n i z) = f x := by
  have e1 : Fimg n f (i + (1 + j)) (r ++ (x ++ w)) = Fimg n f i r ++ (f x ++ Fimg n f j w) := by
    rw [Fimg_app n f (1 + j) (x ++ w) i r hr]
    refine congrArg (Fimg n f i r ++ ·) ?_
    rw [Nat.add_comm 1 j]
    show f (List.take n (x ++ w)) ++ Fimg n f j (List.drop n (x ++ w)) = f x ++ Fimg n f j w
    rw [Found.Owf13.take_app_le n x w (Nat.le_of_eq hx.symm), Found.Owf13.drop_app_le n x w (Nat.le_of_eq hx.symm),
      ← hx, Found.Owf14.take_all', Found.Owf14.drop_all']
    rfl
  have e2 : Fimg n f (i + (1 + j)) z = Fimg n f i z ++ (f (blk n i z) ++ Fimg n f j (List.drop n (List.drop (n * i) z))) := by
    rw [Fimg_split n f (1 + j) i z, Nat.add_comm 1 j]
    rfl
  rw [e1, e2] at he
  have hzi : n * i <= z.length := by
    rw [hz, Nat.mul_add]
    exact Nat.le_add_right _ _
  have hl1 : (Fimg n f i z).length = (Fimg n f i r).length := by
    rw [len_Fimg n l f hf i z hzi, len_Fimg n l f hf i r (Nat.le_of_eq hr.symm)]
  have c1 := (app_cancel _ _ _ _ hl1 he).2
  have hb : (blk n i z).length = n := by
    show (List.take n (List.drop (n * i) z)).length = n
    refine len_take_le n _ ?_
    cases Found.Owf10.exists_add _ _ hzi with
    | intro d hd =>
      rw [len_drop (n * i) z d hd.symm]
      have t : n * i + n <= n * i + d := by
        rw [hd, hz, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_left (Nat.le_add_right n (n * j)) _
      exact Found.Owf3.add_cancel_le _ _ _ t
  have hl2 : (f (blk n i z)).length = (f x).length := by rw [hf _ hb, hf _ hx]
  exact (app_cancel _ _ _ _ hl2 c1).1

end Found.Owf15

#print axioms Found.Owf15.Fimg_split
#print axioms Found.Owf15.len_take_le
#print axioms Found.Owf15.len_Fimg
#print axioms Found.Owf15.app_cancel
#print axioms Found.Owf15.extract
