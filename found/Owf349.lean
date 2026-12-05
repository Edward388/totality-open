/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 349. found/Owf349 -- the generators of an injective f are injective (T332,
  Liu--Pass forward in average form, 9).

  Ggl f n s = f (take n s) ++ (drop n s ++ [<take n s, drop n s>]) on 2n-bit seeds and the padded
  Gp f (Owf29) on seeds of any length are injective when f is injective and keeps lengths: the
  pieces of the output have fixed lengths, so equal outputs have equal pieces.
    * take_drop: take n s ++ drop n s = s;
    * ggl_len, ggl_inj: Ggl f n is injective on 2n-bit seeds;
    * gp_inj: Gp f is injective on N-bit seeds for every N.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf348

namespace Found.Owf349

open Found.Owf13 (len_app' len_drop)
open Found.Owf15 (len_take_le)
open Found.Owf28 (Ggl)
open Found.Owf29 (Gp hlen rlen hlen_rlen)
open Found.Owf36 (InjOn)
open Found.Owf331 (app_cancel)

theorem take_drop : forall (n : Nat) (s : List Bool), List.take n s ++ List.drop n s = s
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: s => congrArg (List.cons b) (take_drop n s)

section
variable (f : List Bool -> List Bool) (hf : forall u, (f u).length = u.length)
include hf

theorem ggl_len (n : Nat) (s : List Bool) (hs : s.length = n + n) : (Ggl f n s).length = n + (n + 1) := by
  have ht : (List.take n s).length = n := len_take_le n s (by rw [hs]; exact Nat.le_add_right n n)
  have hd : (List.drop n s).length = n := len_drop n s n hs
  show (f (List.take n s) ++ (List.drop n s ++ [Found.Owf19.ip (List.take n s) (List.drop n s)])).length = _
  rw [len_app', len_app', hf, ht, hd]
  rfl

theorem ggl_inj (n : Nat) (hi : InjOn f n) : InjOn (Ggl f n) (n + n) := by
  intro x y hx hy h
  have htx : (List.take n x).length = n := len_take_le n x (by rw [hx]; exact Nat.le_add_right n n)
  have hty : (List.take n y).length = n := len_take_le n y (by rw [hy]; exact Nat.le_add_right n n)
  have hdx : (List.drop n x).length = n := len_drop n x n hx
  have hdy : (List.drop n y).length = n := len_drop n y n hy
  have c1 := app_cancel (f (List.take n x)) (f (List.take n y)) _ _ (by rw [hf, hf, htx, hty]) h
  have c2 := app_cancel (List.drop n x) (List.drop n y) _ _ (hdx.trans hdy.symm) c1.2
  have ht := hi _ _ htx hty c1.1
  rw [<- take_drop n x, <- take_drop n y, ht, c2.1]

theorem gp_inj (hi : forall n, InjOn f n) (N : Nat) : InjOn (Gp f) N := by
  intro x y hx hy h
  let k := hlen N
  have hle : k + k <= N := Nat.le_trans (Nat.le_add_right _ (rlen N)) (Nat.le_of_eq (hlen_rlen N))
  have htx : (List.take (k + k) x).length = k + k := len_take_le _ x (by rw [hx]; exact hle)
  have hty : (List.take (k + k) y).length = k + k := len_take_le _ y (by rw [hy]; exact hle)
  have hgx : (Ggl f k (List.take (k + k) x)).length = (Ggl f k (List.take (k + k) y)).length :=
    (ggl_len f hf k _ htx).trans (ggl_len f hf k _ hty).symm
  have hxk : hlen x.length = k := congrArg hlen hx
  have hyk : hlen y.length = k := congrArg hlen hy
  have h' : Ggl f k (List.take (k + k) x) ++ List.drop (k + k) x = Ggl f k (List.take (k + k) y) ++ List.drop (k + k) y := by
    have ex : Gp f x = Ggl f k (List.take (k + k) x) ++ List.drop (k + k) x := by
      show Ggl f (hlen x.length) (List.take (hlen x.length + hlen x.length) x) ++ List.drop (hlen x.length + hlen x.length) x = _
      rw [hxk]
    have ey : Gp f y = Ggl f k (List.take (k + k) y) ++ List.drop (k + k) y := by
      show Ggl f (hlen y.length) (List.take (hlen y.length + hlen y.length) y) ++ List.drop (hlen y.length + hlen y.length) y = _
      rw [hyk]
    rw [<- ex, <- ey]
    exact h
  have c := app_cancel _ _ _ _ hgx h'
  have ht := ggl_inj f hf k (hi k) _ _ htx hty c.1
  rw [<- take_drop (k + k) x, <- take_drop (k + k) y, ht, c.2]

end

end Found.Owf349

#print axioms Found.Owf349.take_drop
#print axioms Found.Owf349.ggl_len
#print axioms Found.Owf349.ggl_inj
#print axioms Found.Owf349.gp_inj
