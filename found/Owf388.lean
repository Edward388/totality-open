/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 388. found/Owf388 -- the hard-core sums of a distinguisher that meets the step
  specification are the two sides G1, G0 of the hybrid bound
  (T332, Liu--Pass forward for general one-way functions, C2e (b3) 9).

  Inputs are x ++ (hc ++ (g ++ s2)) (lengths n, (n+1) n, L, r1); Fw is the visible output (FG).
  The window is m <= valB g < m + G with m + G <= n + 1 and m + G <= 2^L.  For guess k = valB g
  the step has tail length i = (m + G) - (k + 1); the seed hc is read as aOf (k n bits),
  an unused n-bit vector, ROf (i n bits) and zOf (the rest).  If d answers
      Tz x s2 (zOf hc) (JA k (i+1) x (aOf hc) (rx ++ ROf hc)) (rT k x (aOf hc) ++ (b' xor <s, r'>) :: tk i U)
  on Fw w ++ ((rx ++ r') ++ [b']), then
    * aOf, ROf, zOf, parts; sub_aa: (m + a) - (m + b) = a - b; heq_ok;
    * glue1: sum_w [sgW w] sum_r gB d (Fw w) w r = G1 Tz lay n r1 zl m G C U;
    * glue0: the same with uB and G0;
  with zl = (n + 1 - (m + G)) n and C = 2^n 2^((n+1) n + (L + r1)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf387

namespace Found.Owf388

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (mul_assoc')
open Found.Owf18 (sumL_congr_mem)
open Found.Owf19 (ip)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf89 (gB uB)
open Found.Owf99 (valB)
open Found.Owf374 (JA)
open Found.Owf381 (rS rS_congr)
open Found.Owf382 (H1u H0u)
open Found.Owf384 (win sgW outer)
open Found.Owf387 (G1 G0)

def aOf (n k : Nat) (hc : List Bool) : List Bool := tk (k * n) hc
def ROf (n k i : Nat) (hc : List Bool) : List Bool := tk (i * n) (dp n (dp (k * n) hc))
def zOf (n k i : Nat) (hc : List Bool) : List Bool := dp (i * n) (dp n (dp (k * n) hc))

theorem parts (n k i : Nat) (a r0 R' z : List Bool) (ha : a.length = k * n) (hr0 : r0.length = n)
    (hR : R'.length = i * n) :
    aOf n k (a ++ (r0 ++ (R' ++ z))) = a /\ ROf n k i (a ++ (r0 ++ (R' ++ z))) = R' /\
      zOf n k i (a ++ (r0 ++ (R' ++ z))) = z := by
  unfold aOf ROf zOf
  rw [tk_app' _ a _ ha, dp_app' _ a _ ha, dp_app' _ r0 _ hr0, tk_app' _ R' _ hR, dp_app' _ R' _ hR]
  exact And.intro rfl (And.intro rfl rfl)

theorem sub_aa : forall m a b : Nat, (m + a) - (m + b) = a - b
  | 0, a, b => by rw [Nat.zero_add, Nat.zero_add]
  | m + 1, a, b => by
    rw [Nat.succ_add, Nat.succ_add]
    exact (Found.Owf379.ss (m + a) (m + b)).trans (sub_aa m a b)

theorem heq_ok (n k i K : Nat) (hk : k + 1 + i = K) (hK : K <= n + 1) :
    (n + 1) * n = k * n + (n + (i * n + (n + 1 - K) * n)) := by
  have e := Found.Owf379.sub_ok K (n + 1) hK
  generalize n + 1 - K = z0 at e
  rw [<- e, <- hk]
  lib_nat

theorem win_k (m G k : Nat) (h : win m (m + G) k = true) : m <= k /\ k + 1 <= m + G := by
  unfold win at h
  cases h1 : Nat.ble m k with
  | false => rw [h1] at h; exact Bool.noConfusion h
  | true =>
    rw [h1] at h
    exact And.intro (Found.Owf48.ble_t _ _ h1) (Found.Owf48.ble_t _ _ h)

/-- The tail length of the step with guess k. -/
def tl (m G k : Nat) : Nat := (m + G) - (k + 1)

theorem tl_at (m G j : Nat) : tl m G (m + j) = G - (j + 1) := sub_aa m G (j + 1)

theorem k_split (m G k : Nat) (h : k + 1 <= m + G) : k + 1 + tl m G k = m + G :=
  Found.Owf379.sub_ok (k + 1) (m + G) h

/-- The specification of the step distinguisher. -/
def Spec (d : List Bool -> Bool) (Fw : List Bool -> List Bool)
    (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n L r1 m G : Nat) (U : List Bool) : Prop :=
  forall x hc g s2 rx r', x.length = n -> hc.length = (n + 1) * n -> g.length = L -> s2.length = r1 ->
    lay x = true -> win m (m + G) (valB g) = true -> rx.length = n -> r'.length = (hc ++ (g ++ s2)).length ->
    forall b' : Bool,
    d (Fw (x ++ (hc ++ (g ++ s2))) ++ ((rx ++ r') ++ [b'])) =
      Tz x s2 (zOf n (valB g) (tl m G (valB g)) hc)
        (JA (valB g) (tl m G (valB g) + 1) x (aOf n (valB g) hc) (rx ++ ROf n (valB g) (tl m G (valB g)) hc))
        (rT (valB g) x (aOf n (valB g) hc) ++ (xb b' (ip (hc ++ (g ++ s2)) r') :: tk (tl m G (valB g)) U))

theorem glue1 (d : List Bool -> Bool) (Fw : List Bool -> List Bool)
    (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n L r1 m G : Nat) (U : List Bool) (hK : m + G <= n + 1) (hKL : m + G <= pow2 L)
    (hd : Spec d Fw Tz lay n L r1 m G U) :
    sumL (fun w => bv (sgW lay n L m (m + G) w) * sumL (gB d (Fw w) w) (allBits (n + ((n + 1) * n + (L + r1)))))
        (allBits (n + ((n + 1) * n + (L + r1)))) =
      G1 Tz lay n r1 ((n + 1 - (m + G)) * n) m G (pow2 n * pow2 ((n + 1) * n + (L + r1))) U := by
  let C := pow2 n * pow2 ((n + 1) * n + (L + r1))
  let zl := (n + 1 - (m + G)) * n
  let B : List Bool -> Nat -> List Bool -> Nat := fun x k s2 =>
    sumL (fun z => H1u (Tz x s2 z) x k (tl m G k) (tk (tl m G k) U)) (allBits zl) * C
  rw [outer lay n L r1 m (m + G) (Nat.le_add_right m G) hKL _ B ?hS]
  case hS =>
    intro x g s2 hx hg hs2 hl hw
    have ⟨_, hk1⟩ := win_k m G (valB g) hw
    have hgs : (g ++ s2).length = L + r1 := by rw [len_app, hg, hs2]
    have heq : (x.length + 1) * x.length =
        valB g * x.length + (x.length + (tl m G (valB g) * x.length + zl)) := by
      rw [hx]
      exact heq_ok n (valB g) (tl m G (valB g)) (m + G) (k_split m G (valB g) hk1) hK
    have hb := Found.Owf383.blk1 d (fun hc => Fw (x ++ (hc ++ (g ++ s2)))) x (g ++ s2) (valB g) (tl m G (valB g)) zl
      (tk (tl m G (valB g)) U) (Tz x s2)
      (fun hc rx b => Tz x s2 (zOf n (valB g) (tl m G (valB g)) hc)
        (JA (valB g) (tl m G (valB g) + 1) x (aOf n (valB g) hc) (rx ++ ROf n (valB g) (tl m G (valB g)) hc))
        (rT (valB g) x (aOf n (valB g) hc) ++ (b :: tk (tl m G (valB g)) U)))
      heq
      (fun hc hhc rx r' hrx hr' b' => hd x hc g s2 rx r' hx (by rw [<- hx]; exact hhc) hg hs2 hl hw
        (by rw [<- hx]; exact hrx) hr' b')
      (fun a r0 R' z ha hr0 hR hz rx b => by
        have p := parts n (valB g) (tl m G (valB g)) a r0 R' z (by rw [<- hx]; exact ha) (by rw [<- hx]; exact hr0)
          (by rw [<- hx]; exact hR)
        show Tz x s2 (zOf n (valB g) (tl m G (valB g)) (a ++ (r0 ++ (R' ++ z))))
          (JA (valB g) (tl m G (valB g) + 1) x (aOf n (valB g) (a ++ (r0 ++ (R' ++ z))))
            (rx ++ ROf n (valB g) (tl m G (valB g)) (a ++ (r0 ++ (R' ++ z)))))
          (rT (valB g) x (aOf n (valB g) (a ++ (r0 ++ (R' ++ z)))) ++ (b :: tk (tl m G (valB g)) U)) = _
        rw [p.1, p.2.1, p.2.2])
    rw [hx, hgs] at hb
    refine hb.trans ?_
    show _ = sumL (fun z => H1u (Tz x s2 z) x (valB g) (tl m G (valB g)) (tk (tl m G (valB g)) U)) (allBits zl) *
      (pow2 n * pow2 ((n + 1) * n + (L + r1)))
    exact mul_assoc' _ _ _
  unfold G1
  rw [Found.Owf386.add_sub_l m G]
  refine sumL_congr_mem _ _ _ (fun x _ => ?_)
  refine congrArg (fun q => bv (lay x) * q) (rS_congr _ _ G (fun j _ => ?_))
  show sumL (fun s2 => sumL (fun z => H1u (Tz x s2 z) x (m + j) (tl m G (m + j)) (tk (tl m G (m + j)) U))
      (allBits zl) * C) (allBits r1) = _
  rw [tl_at]

theorem glue0 (d : List Bool -> Bool) (Fw : List Bool -> List Bool)
    (Tz : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool) (lay : List Bool -> Bool)
    (n L r1 m G : Nat) (U : List Bool) (hK : m + G <= n + 1) (hKL : m + G <= pow2 L)
    (hd : Spec d Fw Tz lay n L r1 m G U) :
    sumL (fun w => bv (sgW lay n L m (m + G) w) * sumL (uB d (Fw w)) (allBits (n + ((n + 1) * n + (L + r1)))))
        (allBits (n + ((n + 1) * n + (L + r1)))) =
      G0 Tz lay n r1 ((n + 1 - (m + G)) * n) m G (pow2 n * pow2 ((n + 1) * n + (L + r1))) U := by
  let C := pow2 n * pow2 ((n + 1) * n + (L + r1))
  let zl := (n + 1 - (m + G)) * n
  let B : List Bool -> Nat -> List Bool -> Nat := fun x k s2 =>
    sumL (fun z => H0u (Tz x s2 z) x k (tl m G k) (tk (tl m G k) U)) (allBits zl) * C
  rw [outer lay n L r1 m (m + G) (Nat.le_add_right m G) hKL _ B ?hS]
  case hS =>
    intro x g s2 hx hg hs2 hl hw
    have ⟨_, hk1⟩ := win_k m G (valB g) hw
    have hgs : (g ++ s2).length = L + r1 := by rw [len_app, hg, hs2]
    have heq : (x.length + 1) * x.length =
        valB g * x.length + (x.length + (tl m G (valB g) * x.length + zl)) := by
      rw [hx]
      exact heq_ok n (valB g) (tl m G (valB g)) (m + G) (k_split m G (valB g) hk1) hK
    have hb := Found.Owf383.blk0 d (fun hc => Fw (x ++ (hc ++ (g ++ s2)))) x (g ++ s2) (valB g) (tl m G (valB g)) zl
      (tk (tl m G (valB g)) U) (Tz x s2)
      (fun hc rx b => Tz x s2 (zOf n (valB g) (tl m G (valB g)) hc)
        (JA (valB g) (tl m G (valB g) + 1) x (aOf n (valB g) hc) (rx ++ ROf n (valB g) (tl m G (valB g)) hc))
        (rT (valB g) x (aOf n (valB g) hc) ++ (b :: tk (tl m G (valB g)) U)))
      heq
      (fun hc hhc rx r' hrx hr' b' => hd x hc g s2 rx r' hx (by rw [<- hx]; exact hhc) hg hs2 hl hw
        (by rw [<- hx]; exact hrx) hr' b')
      (fun a r0 R' z ha hr0 hR hz rx b => by
        have p := parts n (valB g) (tl m G (valB g)) a r0 R' z (by rw [<- hx]; exact ha) (by rw [<- hx]; exact hr0)
          (by rw [<- hx]; exact hR)
        show Tz x s2 (zOf n (valB g) (tl m G (valB g)) (a ++ (r0 ++ (R' ++ z))))
          (JA (valB g) (tl m G (valB g) + 1) x (aOf n (valB g) (a ++ (r0 ++ (R' ++ z))))
            (rx ++ ROf n (valB g) (tl m G (valB g)) (a ++ (r0 ++ (R' ++ z)))))
          (rT (valB g) x (aOf n (valB g) (a ++ (r0 ++ (R' ++ z)))) ++ (b :: tk (tl m G (valB g)) U)) = _
        rw [p.1, p.2.1, p.2.2])
    rw [hx, hgs] at hb
    refine hb.trans ?_
    show _ = sumL (fun z => H0u (Tz x s2 z) x (valB g) (tl m G (valB g)) (tk (tl m G (valB g)) U)) (allBits zl) *
      (pow2 n * pow2 ((n + 1) * n + (L + r1)))
    exact mul_assoc' _ _ _
  unfold G0
  rw [Found.Owf386.add_sub_l m G]
  refine sumL_congr_mem _ _ _ (fun x _ => ?_)
  refine congrArg (fun q => bv (lay x) * q) (rS_congr _ _ G (fun j _ => ?_))
  show sumL (fun s2 => sumL (fun z => H0u (Tz x s2 z) x (m + j) (tl m G (m + j)) (tk (tl m G (m + j)) U))
      (allBits zl) * C) (allBits r1) = _
  rw [tl_at]

end Found.Owf388

#print axioms Found.Owf388.parts
#print axioms Found.Owf388.sub_aa
#print axioms Found.Owf388.heq_ok
#print axioms Found.Owf388.win_k
#print axioms Found.Owf388.tl_at
#print axioms Found.Owf388.k_split
#print axioms Found.Owf388.glue1
#print axioms Found.Owf388.glue0
