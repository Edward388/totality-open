/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 324. found/Owf324 -- the search loop behind Yao's law (T332L, weak to strong, 7;
  YaoLawB in RMN, Y1b).

  The program for Yao's law does not need the images of the other blocks: they do not depend on
  x, so the advice carries them.  For an entry (p, adv) of the advice list and a trial k the
  advice holds the triple (1^(n p1), pre, suf) with pre ++ (y ++ suf) = U f n p adv k y
  (Owf323.U).  The loop goes through the triples; for each it runs B with budget pe e n on
  enc (pre ++ (y ++ suf)) aB, where aB is the advice of B cut to pe e n + 1 bits, reads n bits
  after the first n p1 bits of the answer, and keeps them when their image is y.
    * take_tk, drop_dp: List.take and List.drop agree with tk and dp (Owf37);
    * yAns, yRun: one triple and the loop as plain functions;
    * yRun_keep, yRun_hit: once an answer with image y is kept the loop keeps one, and a
      successful triple makes the loop end with one;
    * cands, mem_cands: the triples of an advice list;
    * hit_loop: Hit gives a loop result whose image is f x.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf323

namespace Found.Owf324

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (beqL invOut)
open Found.Owf2 (beqL_refl)
open Found.Owf13 (Fimg)
open Found.Owf14 (splits blk)
open Found.Owf18 (Hit)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf212 (encN)
open Found.Owf323 (U)

theorem take_tk : forall (n : Nat) (l : List Bool), List.take n l = tk n l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, b :: l => congrArg (List.cons b) (take_tk n l)

theorem drop_dp : forall (n : Nat) (l : List Bool), List.drop n l = dp n l
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => drop_dp n l

section
variable (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (n : Nat) (y aB : List Bool)

/-- The answer kept after the triple (q, pre, suf). -/
def yAns (q pre suf ans : List Bool) : List Bool :=
  match beqL (f (tk n (dp q.length (optL (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB)))))) y with
  | true => tk n (dp q.length (optL (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB))))
  | false => ans

def yRun : List (List Bool × List Bool × List Bool) -> List Bool -> List Bool
  | [], ans => ans
  | t :: L, ans => yRun L (yAns f B e n y aB t.1 t.2.1 t.2.2 ans)

theorem yAns_keep (q pre suf ans : List Bool) (h : beqL (f ans) y = true) :
    beqL (f (yAns f B e n y aB q pre suf ans)) y = true := by
  cases hb : beqL (f (tk n (dp q.length (optL (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB)))))) y with
  | true =>
    have e1 : yAns f B e n y aB q pre suf ans =
        tk n (dp q.length (optL (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB)))) := by
      unfold yAns
      rw [hb]
    rw [e1]
    exact hb
  | false =>
    have e1 : yAns f B e n y aB q pre suf ans = ans := by
      unfold yAns
      rw [hb]
    rw [e1]
    exact h

theorem yAns_hit (q pre suf ans z : List Bool) (hz : RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB) = some z)
    (hf : beqL (f (tk n (dp q.length z))) y = true) :
    beqL (f (yAns f B e n y aB q pre suf ans)) y = true := by
  have e1 : yAns f B e n y aB q pre suf ans = tk n (dp q.length z) := by
    unfold yAns
    rw [hz]
    show (match beqL (f (tk n (dp q.length z))) y with
      | true => tk n (dp q.length z)
      | false => ans) = _
    rw [hf]
  rw [e1]
  exact hf

theorem yRun_keep : forall (L : List (List Bool × List Bool × List Bool)) (ans : List Bool),
    beqL (f ans) y = true -> beqL (f (yRun f B e n y aB L ans)) y = true
  | [], _, h => h
  | t :: L, ans, h => yRun_keep L _ (yAns_keep f B e n y aB t.1 t.2.1 t.2.2 ans h)

theorem yRun_hit (q pre suf z : List Bool) (hz : RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB) = some z)
    (hf : beqL (f (tk n (dp q.length z))) y = true) :
    forall (L : List (List Bool × List Bool × List Bool)) (ans : List Bool),
      (q, pre, suf) ∈ L -> beqL (f (yRun f B e n y aB L ans)) y = true
  | [], _, h => by cases h
  | t :: L, ans, h => by
    cases h with
    | head => exact yRun_keep f B e n y aB L _ (yAns_hit f B e n y aB q pre suf ans z hz hf)
    | tail _ h' => exact yRun_hit q pre suf z hz hf L _ h'

end

/-- The triples of one entry over the trials, and of an advice list. -/
def pre0 (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) (k : Nat × Nat) : List Bool :=
  Fimg n f p.1 (List.take (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv))

def suf0 (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) (k : Nat × Nat) : List Bool :=
  Fimg n f p.2 (List.drop (n * p.1) (blk (n * p.1 + n * p.2) k.1 adv))

def trip (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) :
    List (Nat × Nat) -> List (List Bool × List Bool × List Bool)
  | [] => []
  | k :: ks => (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k) :: trip f n p adv ks

def appT : List (List Bool × List Bool × List Bool) -> List (List Bool × List Bool × List Bool) ->
    List (List Bool × List Bool × List Bool)
  | [], L => L
  | t :: K, L => t :: appT K L

def cands (f : List Bool -> List Bool) (n T : Nat) : List ((Nat × Nat) × List Bool) ->
    List (List Bool × List Bool × List Bool)
  | [] => []
  | pa :: tl => appT (trip f n pa.1 pa.2 (splits T)) (cands f n T tl)

theorem mem_appL : forall (K L : List (List Bool × List Bool × List Bool)) (t : List Bool × List Bool × List Bool),
    t ∈ K -> t ∈ appT K L
  | [], _, _, h => by cases h
  | _ :: K, L, t, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_appL K L t h')

theorem mem_appR : forall (K L : List (List Bool × List Bool × List Bool)) (t : List Bool × List Bool × List Bool),
    t ∈ L -> t ∈ appT K L
  | [], _, _, h => h
  | _ :: K, L, t, h => List.Mem.tail _ (mem_appR K L t h)

theorem mem_trip (f : List Bool -> List Bool) (n : Nat) (p : Nat × Nat) (adv : List Bool) :
    forall (ks : List (Nat × Nat)) (k : Nat × Nat), k ∈ ks ->
      (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k) ∈ trip f n p adv ks
  | [], _, h => by cases h
  | _ :: ks, k, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_trip f n p adv ks k h')

theorem mem_cands (f : List Bool -> List Bool) (n T : Nat) (k : Nat × Nat) (hk : k ∈ splits T) :
    forall (tl : List ((Nat × Nat) × List Bool)) (p : Nat × Nat) (adv : List Bool), (p, adv) ∈ tl ->
      (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k) ∈ cands f n T tl
  | [], _, _, h => by cases h
  | pa :: tl, p, adv, h => by
    cases h with
    | head => exact mem_appL _ _ _ (mem_trip f n p adv (splits T) k hk)
    | tail _ h' => exact mem_appR _ _ _ (mem_cands f n T k hk tl p adv h')

theorem hit_loop (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (n m T : Nat) (advB : List Bool)
    (tl : List ((Nat × Nat) × List Bool)) (x ans : List Bool) (h : Hit RMN encN f B e n m T advB tl x) :
    invOut f x (some (yRun f B e n (f x) (Found.Owf141.tk (pe e n + 1) advB) (cands f n T tl) ans)) = true := by
  have ⟨p, adv, hmem, _, k, hk, z, hz, hfz⟩ := h
  have hz0 : RMN.run B (pe e n) (enc (pre0 f n p adv k ++ (f x ++ suf0 f n p adv k)) advB) = some z := hz
  have loc : tk (pe e n + 1) (enc (pre0 f n p adv k ++ (f x ++ suf0 f n p adv k))
      (Found.Owf141.tk (pe e n + 1) advB)) =
      tk (pe e n + 1) (enc (pre0 f n p adv k ++ (f x ++ suf0 f n p adv k)) advB) :=
    Found.Owf166.pfx_eq (pe e n + 1) advB _
  have hz1 : RMN.run B (pe e n) (enc (pre0 f n p adv k ++ (f x ++ suf0 f n p adv k))
      (Found.Owf141.tk (pe e n + 1) advB)) = some z := by
    have l2 := Found.Owf141.frun_local B.1 B.2 (pe e n) _ _
      ((Found.Owf158.tk_eq _ _).trans (loc.trans (Found.Owf158.tk_eq _ _).symm))
    exact l2.trans hz0
  have hb : tk n (dp (tr (n * p.1)).length z) = blk n p.1 z := by
    rw [tr_len]
    show tk n (dp (n * p.1) z) = List.take n (List.drop (n * p.1) z)
    rw [drop_dp, take_tk]
  have hf : beqL (f (tk n (dp (tr (n * p.1)).length z))) (f x) = true := by
    rw [hb, hfz]
    exact beqL_refl _
  exact yRun_hit f B e n (f x) _ _ _ _ z hz1 hf (cands f n T tl) ans (mem_cands f n T k hk tl p adv hmem)

end Found.Owf324

#print axioms Found.Owf324.take_tk
#print axioms Found.Owf324.drop_dp
#print axioms Found.Owf324.yAns_keep
#print axioms Found.Owf324.yAns_hit
#print axioms Found.Owf324.yRun_keep
#print axioms Found.Owf324.yRun_hit
#print axioms Found.Owf324.mem_appL
#print axioms Found.Owf324.mem_appR
#print axioms Found.Owf324.mem_trip
#print axioms Found.Owf324.mem_cands
#print axioms Found.Owf324.hit_loop
