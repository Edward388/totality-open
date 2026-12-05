/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 139. found/Owf139 -- rearrange, then run at an exact budget (T332L, the
  rearrangement laws, 1).

  A law of the form "D' on x behaves as D on rho x at budget pe b n" reduces to one
  polynomial-time stage list Rs that maps x to enc (rho x) (1^n):
    * frun_app: frun (p ++ q) t x = frun q t y when frun p t x = some y;
    * frun_le: a finished run stays finished with more fuel;
    * pre_clock: if Rs gives enc (rho x) (1^n) within pe r n steps and |rho x| <= pe c n
      (for every x in a family P n), then Rs ++ [CompN A b] at budget pe (preB ..) n equals
      A at budget pe b n on rho x;
    * pre_acc: the same for the accept bit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf138

namespace Found.Owf139

open Found.Pnp3 (OM PE pe pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf124 (pick)
open Found.Owf125 (frun RMF frun_mono_add)
open Found.Owf132 (CompN bndN bP clockN_rmf)

theorem frun_app : forall (p q : List (List Ins)) (t : Nat) (x y : List Bool),
    frun p t x = some y -> frun (p ++ q) t x = frun q t y
  | [], _, _, _, _, h => by cases h; rfl
  | I :: ps, q, t, x, y, h => by
    have h' : pick (resRM I t x) (frun ps t) none = some y := h
    cases hr : resRM I t x with
    | none => rw [hr] at h'; cases h'
    | some w =>
      rw [hr] at h'
      show pick (resRM I t x) (frun (ps ++ q) t) none = _
      rw [hr]
      exact frun_app ps q t w y h'

theorem frun_le (ps : List (List Ins)) (t t' : Nat) (x z : List Bool) (h : frun ps t x = some z) (ht : t <= t') :
    frun ps t' x = some z := by
  cases Found.Pnp85.le_dest ht with
  | intro d hd =>
    rw [← hd]
    exact frun_mono_add ps t x z h d

def preB (r c b : PE) (k : Nat) : PE := .add r (bP k b c)

theorem bnd_ok (k : Nat) (b c : PE) (n L : Nat) (hL : L <= pe c n) : bndN k b n L <= pe (bP k b c) n := by
  show (4 * L + 2) + k * Found.Pnp36.ecost b n + (3 * L + 1) + k * (8 * pe b n + 3) <=
    (7 * pe c n + 3) + k * pe (Found.Pnp42.ecP b) n + k * (8 * pe b n + 3)
  rw [Found.Pnp42.ecP_pe]
  have e : (4 * L + 2) + k * Found.Pnp36.ecost b n + (3 * L + 1) = (7 * L + 3) + k * Found.Pnp36.ecost b n := by
    generalize k * Found.Pnp36.ecost b n = Q
    lib_nat
  rw [e]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hL) 3) _) _

theorem pre_clock (Rs : List (List Ins)) (r c : PE) (rho : List Bool -> List Bool) (P : Nat -> List Bool -> Prop)
    (hR : forall n x, P n x -> frun Rs (pe r n) x = some (enc (rho x) (tr n)))
    (hl : forall n x, P n x -> (rho x).length <= pe c n) (A : List (List Ins)) (b : PE) :
    forall n x, P n x -> frun (Rs ++ [CompN A b]) (pe (preB r c b A.length) n) x = frun A (pe b n) (rho x) := by
  intro n x hx
  have h1 : frun Rs (pe (preB r c b A.length) n) x = some (enc (rho x) (tr n)) :=
    frun_le Rs _ _ x _ (hR n x hx) (Nat.le_add_right _ _)
  rw [frun_app Rs [CompN A b] _ x _ h1]
  exact clockN_rmf A b n (rho x) _
    (Nat.le_trans (bnd_ok A.length b c n (rho x).length (hl n x hx)) (Nat.le_add_left _ _))

theorem pre_acc (Rs : List (List Ins)) (r c : PE) (rho : List Bool -> List Bool) (P : Nat -> List Bool -> Prop)
    (hR : forall n x, P n x -> frun Rs (pe r n) x = some (enc (rho x) (tr n)))
    (hl : forall n x, P n x -> (rho x).length <= pe c n) (A : List (List Ins)) (b : PE) :
    forall n x, P n x -> Found.Owf3.acc RMF (Rs ++ [CompN A b]) (pe (preB r c b A.length) n) x =
      Found.Owf3.acc RMF A (pe b n) (rho x) := by
  intro n x hx
  show Found.Owf3.bitOut (frun (Rs ++ [CompN A b]) _ x) = Found.Owf3.bitOut (frun A (pe b n) (rho x))
  rw [pre_clock Rs r c rho P hR hl A b n x hx]

end Found.Owf139

#print axioms Found.Owf139.frun_app
#print axioms Found.Owf139.frun_le
#print axioms Found.Owf139.bnd_ok
#print axioms Found.Owf139.pre_clock
#print axioms Found.Owf139.pre_acc
