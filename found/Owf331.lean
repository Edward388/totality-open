/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 331. found/Owf331 -- inverting the padded direct product (T332L, weak to strong, 14).

  For f with |f u| = lf |u|, the direct product of m blocks of length n has length m lf n
  (fimg_len).  The function FP of Owf330 writes 1^N in front of its value, so an FP-preimage z
  of FP (u ++ w) (|u| = Ld n, n = nOf Ld (Ld n + |w|)) has the same length; its first Ld n bits
  have the same direct-product image as u (fp_inv).  So a direct-product inverter may answer
  tk (Ld n) z.
    * split_at, take_app_exact, app_cancel: lists cut at a given length;
    * fimg_len: |Fimg n f j v| = j lf n when |v| = n j;
    * fp_app: FP (u ++ w) = <1^N, Fimg u ++ w>;
    * fp_inv: FP z = FP (u ++ w) gives |tk (Ld n) z| = Ld n and Fimg (tk (Ld n) z) = Fimg u.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf330

namespace Found.Owf331

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf13 (Fimg)
open Found.Owf18 (mlen)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf140 (lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf324 (take_tk drop_dp)
open Found.Owf330 (Ld FP)

theorem split_at : forall (a b : Nat) (v : List Bool), v.length = a + b ->
    Exists fun x => Exists fun y => v = x ++ y /\ x.length = a /\ y.length = b
  | 0, b, v, h => Exists.intro [] (Exists.intro v (And.intro rfl (And.intro rfl (h.trans (Nat.zero_add b)))))
  | a + 1, b, [], h => by
    have h' : 0 = a + b + 1 := h.trans (Nat.add_right_comm a 1 b)
    cases h'
  | a + 1, b, c :: v, h => by
    have h' : v.length = a + b := by
      have h2 : v.length + 1 = a + b + 1 := by
        rw [Nat.add_right_comm a 1 b] at h
        exact h
      exact Nat.succ.inj h2
    have ⟨x, y, e, hx, hy⟩ := split_at a b v h'
    exact Exists.intro (c :: x) (Exists.intro y (And.intro (congrArg (List.cons c) e)
      (And.intro (congrArg (fun k => k + 1) hx) hy)))

theorem take_app_exact : forall (a b : List Bool), List.take a.length (a ++ b) = a
  | [], _ => rfl
  | c :: a, b => congrArg (List.cons c) (take_app_exact a b)

theorem app_cancel : forall (a c b d : List Bool), a.length = c.length -> a ++ b = c ++ d -> a = c /\ b = d
  | [], [], _, _, _, h => And.intro rfl h
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | x :: a, y :: c, b, d, h, e => by
    have ⟨hx, he⟩ := List.cons.inj e
    have r := app_cancel a c b d (Nat.succ.inj h) he
    exact And.intro (by rw [hx, r.1]) r.2

theorem fimg_len (f : List Bool -> List Bool) (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length) (n : Nat) :
    forall (j : Nat) (v : List Bool), v.length = n * j -> (Fimg n f j v).length = j * lf n
  | 0, _, _ => (Nat.zero_mul _).symm
  | j + 1, v, h => by
    have ⟨x, y, e, hx, hy⟩ := split_at n (n * j) v (Eq.trans h (Eq.trans (Nat.mul_succ n j) (Nat.add_comm (n * j) n)))
    rw [e]
    show (f (List.take n (x ++ y)) ++ Fimg n f j (List.drop n (x ++ y))).length = (j + 1) * lf n
    have t1 : List.take n (x ++ y) = x := by
      rw [<- hx]
      exact take_app_exact x y
    have t2 : List.drop n (x ++ y) = y := by
      rw [<- hx]
      exact Found.Owf14.drop_len x y
    rw [t1, t2, lenB_app, hf x, hx, fimg_len f lf hf n j y hy, Found.Owf327.succ_mul', Nat.add_comm]

theorem tk_app_exact (u w : List Bool) : tk u.length (u ++ w) = u := by
  rw [<- take_tk]
  exact take_app_exact u w

theorem dp_app_exact (u w : List Bool) : dp u.length (u ++ w) = w := by
  rw [<- drop_dp]
  exact Found.Owf14.drop_len u w

theorem fp_app (q : PE) (f : List Bool -> List Bool) (n : Nat) (u w : List Bool) (hu : u.length = Ld q n)
    (hn : nOf (Ld q) (Ld q n + w.length) = n) :
    FP q f (u ++ w) = enc (tr (Ld q n + w.length)) (Fimg n f (mlen q n) u ++ w) := by
  have hl : (u ++ w).length = Ld q n + w.length := by rw [lenB_app, hu]
  unfold FP
  rw [hl, hn, <- hu, tk_app_exact, dp_app_exact]

theorem tk_len_ge : forall (k : Nat) (z : List Bool), k <= z.length -> (tk k z).length = k
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: z, h => congrArg (fun i => i + 1) (tk_len_ge k z (Nat.le_of_succ_le_succ h))

theorem fp_inv (q : PE) (f : List Bool -> List Bool) (lf : Nat -> Nat) (hf : forall u, (f u).length = lf u.length)
    (n : Nat) (u w z : List Bool) (hu : u.length = Ld q n) (hn : nOf (Ld q) (Ld q n + w.length) = n)
    (h : FP q f z = FP q f (u ++ w)) :
    (tk (Ld q n) z).length = Ld q n /\ Fimg n f (mlen q n) (tk (Ld q n) z) = Fimg n f (mlen q n) u := by
  rw [fp_app q f n u w hu hn] at h
  have h1 := congrArg fE h
  have h2 := congrArg sE h
  unfold FP at h1 h2
  rw [fE_enc, fE_enc] at h1
  rw [sE_enc, sE_enc] at h2
  have hz : z.length = Ld q n + w.length := by
    have := congrArg List.length h1
    rw [tr_len, tr_len] at this
    exact this
  rw [hz, hn] at h2
  have hk : (tk (Ld q n) z).length = Ld q n := tk_len_ge _ z (by rw [hz]; exact Nat.le_add_right _ _)
  have hmn : Ld q n = n * mlen q n := rfl
  have l1 : (Fimg n f (mlen q n) (tk (Ld q n) z)).length = (Fimg n f (mlen q n) u).length := by
    rw [fimg_len f lf hf n (mlen q n) _ (hk.trans hmn), fimg_len f lf hf n (mlen q n) _ (hu.trans hmn)]
  exact And.intro hk (app_cancel _ _ _ _ l1 h2).1

end Found.Owf331

#print axioms Found.Owf331.split_at
#print axioms Found.Owf331.take_app_exact
#print axioms Found.Owf331.app_cancel
#print axioms Found.Owf331.fimg_len
#print axioms Found.Owf331.tk_app_exact
#print axioms Found.Owf331.dp_app_exact
#print axioms Found.Owf331.fp_app
#print axioms Found.Owf331.tk_len_ge
#print axioms Found.Owf331.fp_inv
