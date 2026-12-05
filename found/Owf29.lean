/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 29. found/Owf29 -- the generator on every seed length: seeds of length 2h + rho
  (rho <= 1) are cut into 2h bits for Ggl and rho bits copied, which gives the PRGa form of
  piece 9; a one-way permutation with the Goldreich--Levin laws gives a one-bit-stretch
  generator, and then (piece 10) any polynomial stretch.

    * hlen, rlen: m = hlen m + hlen m + rlen m with rlen m <= 1;
    * Gp f s: the padded generator;
    * AppLaw: a distinguisher on u ++ w is a distinguisher on u with w in its advice;
    * mono_E: a generator inequality for E' gives it for every E <= E';
    * pad_fool: the inequality of hc_prg on 2h-bit seeds gives it on (2h + rho)-bit seeds;
    * owp_prga: PermF, HardCore and the laws give PRGa for Gp f;
    * owp_prg: StrongOWa and GLLaw in place of HardCore (piece 27).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf28

namespace Found.Owf29

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc add_mul' add_cancel_le)
open Found.Owf5 (pow2_add)
open Found.Owf8 (sumL count_split len_allBits)
open Found.Owf9 (sumL_mulR sumL_add PRGa cntGa cntUa)
open Found.Owf10 (sumL_bv sumL_congr mul_comm' mul_assoc' exists_add)
open Found.Owf13 (len_app')
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (take_mem drop_mem sumL_const_eq)
open Found.Owf28 (Ggl PermF PredLaw hc_prg)

def hlen : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => hlen k + 1

def rlen : Nat -> Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => rlen k

theorem ar2 (a r : Nat) : (a + 1) + (a + 1) + r = (a + a + r) + 2 := by
  rw [Found.Owf23.add_swap4 a 1 a 1, Nat.add_right_comm (a + a) (1 + 1) r]

theorem hlen_rlen : forall m, hlen m + hlen m + rlen m = m
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show (hlen k + 1) + (hlen k + 1) + rlen k = k + 2
    rw [ar2, hlen_rlen k]

theorem rlen_le : forall m, rlen m <= 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | k + 2 => rlen_le k

theorem hlen_eq : forall (h r : Nat), r <= 1 -> hlen (h + h + r) = h /\ rlen (h + h + r) = r
  | 0, 0, _ => And.intro rfl rfl
  | 0, 1, _ => And.intro rfl rfl
  | 0, k + 2, hr => absurd (Nat.le_of_succ_le_succ hr) (Nat.not_succ_le_zero k)
  | h + 1, r, hr => by
    rw [ar2 h r]
    have ih := hlen_eq h r hr
    exact And.intro (congrArg (· + 1) ih.1) ih.2

def Gp (f : List Bool -> List Bool) (s : List Bool) : List Bool :=
  Ggl f (hlen s.length) (List.take (hlen s.length + hlen s.length) s) ++ List.drop (hlen s.length + hlen s.length) s

theorem Gp_app (f : List Bool -> List Bool) (h r : Nat) (hr : r <= 1) (s w : List Bool) (hs : s.length = h + h)
    (hw : w.length = r) : Gp f (s ++ w) = Ggl f h s ++ w := by
  have hl : (s ++ w).length = h + h + r := by rw [len_app', hs, hw]
  show Ggl f (hlen (s ++ w).length) (List.take (hlen (s ++ w).length + hlen (s ++ w).length) (s ++ w)) ++
    List.drop (hlen (s ++ w).length + hlen (s ++ w).length) (s ++ w) = Ggl f h s ++ w
  rw [hl, (hlen_eq h r hr).1, take_mem (h + h) s w hs, drop_mem (h + h) s w hs]

theorem len_Gp (f : List Bool -> List Bool) (hf : forall u, (f u).length = u.length) (s : List Bool) :
    (Gp f s).length = s.length + 1 := by
  have hm := hlen_rlen s.length
  have hle : hlen s.length + hlen s.length <= s.length := by
    exact Nat.le_trans (Nat.le_add_right _ (rlen s.length)) (Nat.le_of_eq hm)
  cases exists_add _ _ hle with
  | intro r hr =>
    let h := hlen s.length
    have ht : (List.take (h + h) s).length = h + h := Found.Owf15.len_take_le _ s hle
    have hd : (List.drop (h + h) s).length = r := Found.Owf13.len_drop _ s r hr.symm
    have ht1 : (List.take h (List.take (h + h) s)).length = h :=
      Found.Owf15.len_take_le h _ (by rw [ht]; exact Nat.le_add_right h h)
    have ht2 : (List.drop h (List.take (h + h) s)).length = h := Found.Owf13.len_drop h _ h ht
    show (f (List.take h (List.take (h + h) s)) ++ (List.drop h (List.take (h + h) s) ++
      [Found.Owf19.ip (List.take h (List.take (h + h) s)) (List.drop h (List.take (h + h) s))]) ++
      List.drop (h + h) s).length = s.length + 1
    rw [len_app', len_app', len_app', hf, ht1, ht2, hd, ← hr]
    show h + (h + 1) + r = h + h + r + 1
    rw [← Nat.add_assoc, Nat.add_right_comm (h + h) 1 r]

def AppLaw (M : OM) (encA : List Bool -> List Bool -> List Bool) (encW : List Bool -> List Bool -> List Bool) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D' : M.Prog => Exists fun b' : PE =>
    forall (h : Nat) (a w u : List Bool), w.length <= 1 ->
      acc M D' (pe b' h) (encA (encW w a) u) = acc M D (pe b (h + h + w.length)) (encA a (u ++ w))

theorem mono_E (X Y K E E' : Nat) (h : X * 2 * E' <= Y * E' + K) (hE : E <= E') : X * 2 * E <= Y * E + K := by
  cases Nat.le_total (X * 2) Y with
  | inl hle => exact Nat.le_trans (Nat.mul_le_mul_right E hle) (Nat.le_add_right _ _)
  | inr hge =>
    cases exists_add Y (X * 2) hge with
    | intro k hk =>
      rw [← hk, add_mul'] at h
      rw [← hk, add_mul']
      have hk2 : k * E' <= K := add_cancel_le _ _ _ h
      exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left k hE) hk2) _

/-- Padding: the 2h-bit inequality gives the PRGa inequality on every seed length. -/
theorem pad_fool (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (D D' : M.Prog) (b b' e e' : PE)
    (hF : Exists fun n0 => forall h, n0 <= h -> forall a' : List Bool,
      count (fun s => acc M D' (pe b' h) (encA a' (Ggl f h s))) (allBits (h + h)) * 2 * (pe e' h + 2) <=
        count (fun u => acc M D' (pe b' h) (encA a' u)) (allBits (h + h + 1)) * (pe e' h + 2) + pow2 (h + h + 1))
    (hlaw : forall (h : Nat) (a w u : List Bool), w.length <= 1 ->
      acc M D' (pe b' h) (encA (encW w a) u) = acc M D (pe b (h + h + w.length)) (encA a (u ++ w)))
    (he : forall h, pe e (h + h + 1) <= pe e' h) :
    Exists fun n0 => forall n, n0 <= n -> forall a,
      (cntGa M encA (Gp f) D b n a * 2) * (pe e n + 2) <= cntUa M encA D b n a * (pe e n + 2) + pow2 (n + 1) := by
  cases hF with
  | intro n0 hn0 =>
    refine Exists.intro (n0 + n0) (fun n hn a => ?_)
    have hm := hlen_rlen n
    have hr := rlen_le n
    generalize hlen n = h at hm
    generalize rlen n = r at hm hr
    subst hm
    have hh : n0 <= h := by
      cases Nat.lt_or_ge h n0 with
      | inr hge => exact hge
      | inl hlt =>
        have t1 : h + h + r <= h + h + 1 := Nat.add_le_add_left hr _
        have t3 : h + h + 1 < (h + 1) + (h + 1) := Nat.lt_succ_of_le (Nat.le_of_eq (Nat.succ_add h h).symm)
        have t2 : h + h + 1 < n0 + n0 := Nat.lt_of_lt_of_le t3 (Nat.add_le_add hlt hlt)
        exact absurd (Nat.le_trans hn t1) (Nat.not_le_of_lt t2)
    let E' := pe e' h + 2
    have hG : count (fun s => acc M D (pe b (h + h + r)) (encA a (Gp f s))) (allBits (h + h + r)) =
        sumL (fun w => count (fun s' => acc M D' (pe b' h) (encA (encW w a) (Ggl f h s'))) (allBits (h + h))) (allBits r) := by
      rw [count_split r (h + h), sumL_congr _ _ (fun s' => (sumL_bv _ _).symm) _, sumL_swap]
      refine sumL_congr_mem _ _ _ (fun w hw => ?_)
      rw [← sumL_bv]
      refine sumL_congr_mem _ _ _ (fun s' hs' => ?_)
      have hwl := allBits_len r w hw
      have hsl := allBits_len (h + h) s' hs'
      show bv (acc M D (pe b (h + h + r)) (encA a (Gp f (s' ++ w)))) = bv (acc M D' (pe b' h) (encA (encW w a) (Ggl f h s')))
      rw [Gp_app f h r hr s' w hsl hwl, hlaw h a w (Ggl f h s') (by rw [hwl]; exact hr), hwl]
    have hU : count (fun u => acc M D (pe b (h + h + r)) (encA a u)) (allBits (h + h + r + 1)) =
        sumL (fun w => count (fun u => acc M D' (pe b' h) (encA (encW w a) u)) (allBits (h + h + 1))) (allBits r) := by
      rw [Nat.add_right_comm (h + h) r 1, count_split r (h + h + 1), sumL_congr _ _ (fun u => (sumL_bv _ _).symm) _,
        sumL_swap]
      refine sumL_congr_mem _ _ _ (fun w hw => ?_)
      rw [← sumL_bv]
      refine sumL_congr _ _ (fun u => ?_) _
      have hwl := allBits_len r w hw
      show bv (acc M D (pe b (h + h + r)) (encA a (u ++ w))) = bv (acc M D' (pe b' h) (encA (encW w a) u))
      rw [hlaw h a w u (by rw [hwl]; exact hr), hwl]
    show count (fun s => acc M D (pe b (h + h + r)) (encA a (Gp f s))) (allBits (h + h + r)) * 2 * (pe e (h + h + r) + 2) <=
      count (fun u => acc M D (pe b (h + h + r)) (encA a u)) (allBits (h + h + r + 1)) * (pe e (h + h + r) + 2) +
        pow2 (h + h + r + 1)
    rw [hG, hU, Nat.add_right_comm (h + h) r 1, pow2_add (h + h + 1) r]
    have hw : forall w, count (fun s' => acc M D' (pe b' h) (encA (encW w a) (Ggl f h s'))) (allBits (h + h)) * 2 * E' <=
        count (fun u => acc M D' (pe b' h) (encA (encW w a) u)) (allBits (h + h + 1)) * E' + pow2 (h + h + 1) :=
      fun w => hn0 h hh (encW w a)
    have hsum := Found.Owf9.sumL_mono _ _ (allBits r) (fun w _ => hw w)
    rw [sumL_add, sumL_const_eq, len_allBits, sumL_mulR (fun w => count _ _) E', sumL_mulR _ E',
      sumL_mulR (fun w => count _ _) 2] at hsum
    refine mono_E _ _ _ _ E' (Nat.le_trans hsum (Nat.le_of_eq ?_)) ?_
    · rw [mul_comm' (pow2 r)]
    · exact Nat.add_le_add_right (Nat.le_trans (pe_mono _ _ (Nat.add_le_add_left hr _) e) (he h)) 2

/-- A one-way permutation with a hard-core bit gives a one-bit-stretch generator on every seed length. -/
theorem owp_prga (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (hf : forall u, (f u).length = u.length) (hp : PermF f) (hc : Found.Owf27.HardCore M encA f)
    (hpl : PredLaw M encA) (hap : AppLaw M encA encW)
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gp f x)) :
    PRGa M encA (Gp f) where
  easy := heasy
  stretch := len_Gp f hf
  fool := fun D b e => by
    cases hap D b with
    | intro D' hD =>
      cases hD with
      | intro b' hD =>
        let e' : PE := comp e (.add (.add .x .x) (.c 1))
        have he : forall h, pe e (h + h + 1) <= pe e' h := fun h => Nat.le_of_eq (pe_comp (.add (.add .x .x) (.c 1)) h e).symm
        exact pad_fool M encA encW f D D' b b' e e' (hc_prg M encA f hp hc hpl D' b' e') hD he

/-- One-way permutation (advice version) with the Goldreich--Levin and generator laws gives a generator. -/
theorem owp_prg (M : OM) (encA encW : List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (hf : forall u, (f u).length = u.length) (hp : PermF f) (hw : Found.Owf27.StrongOWa M encA f)
    (hgl : Found.Owf27.GLLaw M encA f) (hpl : PredLaw M encA) (hap : AppLaw M encA encW)
    (heasy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (Gp f x)) :
    PRGa M encA (Gp f) :=
  owp_prga M encA encW f hf hp (Found.Owf27.gl M encA f hw hgl) hpl hap heasy

end Found.Owf29

#print axioms Found.Owf29.ar2
#print axioms Found.Owf29.hlen_rlen
#print axioms Found.Owf29.rlen_le
#print axioms Found.Owf29.hlen_eq
#print axioms Found.Owf29.Gp_app
#print axioms Found.Owf29.len_Gp
#print axioms Found.Owf29.mono_E
#print axioms Found.Owf29.pad_fool
#print axioms Found.Owf29.owp_prga
#print axioms Found.Owf29.owp_prg
