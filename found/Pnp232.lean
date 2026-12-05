/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 232. found/Pnp232 -- Nechiporuk's bound for element distinctness (O1 route; the
  best known lower bound n^2 / log n for formulas over the full binary basis).

    * W c j i: block i (i <> j) is fixed to its k-bit tag followed by a k-bit segment of a choice
      string c of length k m1 (segment i for i < j, segment i - 1 for i > j); sfix c j;
    * blk_other, blk_self: the blocks of the mixed assignment;
    * sub_diff: different choice strings give different subfunctions of element distinctness
      on block j;
    * ed_lower: a formula over the full binary basis computing element distinctness of m1 + 1
      blocks of 2k bits (m1 + 1 <= 2^k) has at least (m1 + 1)(t + 1) leaves when
      4 * 16^t < 2^(k m1); ed_lower_t: the same when 4 t + 3 <= k m1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp231

namespace Found.Pnp232

open Found.Owf2 (bv)
open Found.Owf1 (beqL)
open Found.Pnp1 (read)
open Found.Pnp9 (pow2)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp115 (Pw)
open Found.Pnp191 (asg)
open Found.Pnp225 (dif dif_add read_off)
open Found.Pnp228 (Fb evb lvb mixY)
open Found.Pnp229 (DiffSub)
open Found.Pnp230 (Yb Yb_disj nechiporuk)
open Found.Pnp231 (bitsOf len_bitsOf bits_inj seg seg_diff blk edB ed_false ed_true)

def pr : Nat -> Nat
  | 0 => 0
  | n + 1 => n

def idx (j i : Nat) : Nat := cond (Nat.blt i j) i (pr i)

def W (k : Nat) (c : List Bool) (j i : Nat) : List Bool := bitsOf k i ++ seg c k (idx j i)

def bo (b v : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => cond (Yb b n v) n (bo b v n)

def sfix (k m : Nat) (c : List Bool) (j v : Nat) : Bool :=
  asg (W k c j (bo (k + k) v m)) (dif (bo (k + k) v m * (k + k)) v)

theorem len_read (a : Nat -> Bool) : forall n s, (read a s n).length = n
  | 0, _ => rfl
  | n + 1, s => congrArg (· + 1) (len_read a n (s + 1))

theorem len_W (k : Nat) (c : List Bool) (j i : Nat) : (W k c j i).length = k + k := by
  show (bitsOf k i ++ read (asg c) (k * idx j i) k).length = k + k
  rw [Found.Pnp192.len_app, len_bitsOf, len_read]

theorem Yb_in (b i r : Nat) (hr : r < b) : Yb b i (i * b + r) = true := by
  show (Nat.ble (i * b) (i * b + r) && Nat.blt (i * b + r) (i * b + b)) = true
  have h1 : Nat.ble (i * b) (i * b + r) = true := Nat.ble_eq_true_of_le (Nat.le_add_right _ r)
  have h2 : Nat.blt (i * b + r) (i * b + b) = true := Nat.ble_eq_true_of_le (Nat.add_le_add_left hr (i * b))
  rw [h1, h2]
  rfl

theorem bo_spec (b v i : Nat) (hi : Yb b i v = true) : forall M, i < M -> bo b v M = i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | M + 1, h => by
    show cond (Yb b M v) M (bo b v M) = i
    cases e : Yb b M v with
    | true => exact Yb_disj b v M i e hi
    | false =>
      cases Nat.lt_or_ge i M with
      | inl l => exact bo_spec b v i hi M l
      | inr g =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ h) g] at hi
        rw [hi] at e
        exact Bool.noConfusion e

theorem s_val (k m : Nat) (c : List Bool) (j i r : Nat) (hi : i < m) (hr : r < k + k) :
    sfix k m c j (i * (k + k) + r) = asg (W k c j i) r := by
  show asg (W k c j (bo (k + k) (i * (k + k) + r) m)) (dif (bo (k + k) (i * (k + k) + r) m * (k + k)) (i * (k + k) + r)) = _
  rw [bo_spec (k + k) _ i (Yb_in (k + k) i r hr) m hi, dif_add]

theorem read_congr (w w' : Nat -> Bool) : forall n s, (forall r, r < n -> w (s + r) = w' (s + r)) -> read w s n = read w' s n
  | 0, _, _ => rfl
  | n + 1, s, h => by
    show w s :: read w (s + 1) n = w' s :: read w' (s + 1) n
    have h0 : w (s + 0) = w' (s + 0) := h 0 (Nat.succ_le_succ (Nat.zero_le n))
    rw [read_congr w w' n (s + 1) (fun r hr => by
      have t := h (r + 1) (Nat.succ_lt_succ hr)
      have e : s + (r + 1) = s + 1 + r := by lib_nat
      rw [e] at t
      exact t)]
    exact congrArg (fun z => z :: read w' (s + 1) n) h0

theorem blk_other (k m : Nat) (c : List Bool) (j i : Nat) (y : Nat -> Bool) (hi : i < m) (hij : i = j -> False) :
    blk (mixY (Yb (k + k) j) y (sfix k m c j)) (k + k) i = W k c j i := by
  have t := read_off (mixY (Yb (k + k) j) y (sfix k m c j)) (W k c j i) (i * (k + k)) (fun r hr => by
    rw [len_W] at hr
    show cond (Yb (k + k) j (i * (k + k) + r)) (y _) (sfix k m c j (i * (k + k) + r)) = _
    cases e : Yb (k + k) j (i * (k + k) + r) with
    | true => exact absurd (Yb_disj (k + k) _ i j (Yb_in (k + k) i r hr) e) hij
    | false => exact s_val k m c j i r hi hr)
  rw [len_W] at t
  exact t

theorem blk_self (k m : Nat) (c : List Bool) (j : Nat) (y : Nat -> Bool) :
    blk (mixY (Yb (k + k) j) y (sfix k m c j)) (k + k) j = read y (j * (k + k)) (k + k) :=
  read_congr _ _ (k + k) _ (fun r hr => by
    show cond (Yb (k + k) j (j * (k + k) + r)) (y _) _ = _
    rw [Yb_in (k + k) j r hr]
    rfl)

theorem app_eq (l1 l2 x x' : List Bool) : l1.length = l2.length -> l1 ++ x = l2 ++ x' -> l1 = l2 /\ x = x' := by
  revert l2
  induction l1 with
  | nil =>
    intro l2 hl e
    cases l2 with
    | nil => exact And.intro rfl e
    | cons _ _ => exact Nat.noConfusion hl
  | cons a l1 ih =>
    intro l2 hl e
    cases l2 with
    | nil => exact Nat.noConfusion hl
    | cons a' l2 =>
      have e' : a :: (l1 ++ x) = a' :: (l2 ++ x') := e
      injection e' with e1 e2
      have r := ih l2 (Nat.succ.inj hl) e2
      rw [e1, r.1]
      exact And.intro rfl r.2

theorem tag_ne (k : Nat) (c c' : List Bool) (j j' i i' m : Nat) (hm : m <= 2 ^ k) (hi : i < m) (hi' : i' < m)
    (hne : i = i' -> False) (e : W k c j i = W k c' j' i') : False :=
  hne (bits_inj k i i' (Nat.lt_of_lt_of_le hi hm) (Nat.lt_of_lt_of_le hi' hm)
    (app_eq _ _ _ _ (by rw [len_bitsOf, len_bitsOf]) e).1)

theorem ne_of_beq (a b : Nat) (h : Nat.beq a b = false) : a = b -> False :=
  Found.Pnp216.ne_of_beq_false a b h

/-- Different choice strings give different subfunctions of element distinctness on block j. -/
theorem sub_diff (k m1 : Nat) (F : Fb) (hF : forall a, evb a F = edB a (k + k) (m1 + 1)) (hm : m1 + 1 <= 2 ^ k)
    (j : Nat) (hj : j < m1 + 1) (c c' : List Bool) (hc : c.length = k * m1) (hc' : c'.length = k * m1)
    (hne : c = c' -> False) :
    DiffSub (Yb (k + k) j) F (sfix k (m1 + 1) c j) (sfix k (m1 + 1) c' j) := by
  cases seg_diff c c' k m1 hc hc' hne with
  | intro p hp =>
    -- the block that receives segment p
    have pick : Exists fun i => i < m1 + 1 /\ (i = j -> False) /\ idx j i = p := by
      cases e : Nat.blt p j with
      | true =>
        refine Exists.intro p (And.intro (Nat.lt_succ_of_lt hp.1) (And.intro (fun t => ?_) ?_))
        · have l : p + 1 <= j := Nat.le_of_ble_eq_true e
          rw [t] at l
          exact Nat.lt_irrefl j l
        · show cond (Nat.blt p j) p (pr p) = p
          rw [e]
          rfl
      | false =>
        have g : j <= p := by
          cases Nat.lt_or_ge p j with
          | inl l =>
            have hb : Nat.blt p j = true := Nat.ble_eq_true_of_le l
            rw [hb] at e
            exact Bool.noConfusion e
          | inr g => exact g
        refine Exists.intro (p + 1) (And.intro (Nat.succ_lt_succ hp.1) (And.intro (fun t => ?_) ?_))
        · rw [← t] at g
          exact Nat.lt_irrefl p g
        · show cond (Nat.blt (p + 1) j) (p + 1) (pr (p + 1)) = p
          cases e2 : Nat.blt (p + 1) j with
          | false => rfl
          | true =>
            have l : p + 1 + 1 <= j := Nat.le_of_ble_eq_true e2
            exact absurd (Nat.le_trans l g) (fun t => Nat.lt_irrefl p (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_of_succ_le t)))
    cases pick with
    | intro i hi =>
      let y : Nat -> Bool := fun v => asg (W k c j i) (dif (j * (k + k)) v)
      have hy : read y (j * (k + k)) (k + k) = W k c j i := by
        have t := read_off y (W k c j i) (j * (k + k)) (fun r _ => by
          show asg (W k c j i) (dif (j * (k + k)) (j * (k + k) + r)) = _
          rw [dif_add])
        rw [len_W] at t
        exact t
      refine Exists.intro y (fun e => ?_)
      rw [hF, hF] at e
      -- with c the block j equals block i
      have hfalse : edB (mixY (Yb (k + k) j) y (sfix k (m1 + 1) c j)) (k + k) (m1 + 1) = false := by
        have bi := blk_other k (m1 + 1) c j i y hi.1 hi.2.1
        have bj := blk_self k (m1 + 1) c j y
        rw [hy] at bj
        cases Nat.lt_or_ge i j with
        | inl l => exact ed_false _ _ _ i j l hj (bi.trans bj.symm)
        | inr g =>
          have l : j < i := by
            cases Nat.lt_or_ge j i with
            | inl l => exact l
            | inr g' => exact absurd (Nat.le_antisymm g' g) hi.2.1
          exact ed_false _ _ _ j i l hi.1 (bj.trans bi.symm)
      -- with c' all blocks differ
      have htrue : edB (mixY (Yb (k + k) j) y (sfix k (m1 + 1) c' j)) (k + k) (m1 + 1) = true := by
        refine ed_true _ _ _ (fun i1 i2 h12 h2 eb => ?_)
        have h1 : i1 < m1 + 1 := Nat.lt_trans h12 h2
        have n12 : i1 = i2 -> False := fun t => by
          rw [t] at h12
          exact Nat.lt_irrefl i2 h12
        have bj := blk_self k (m1 + 1) c' j y
        rw [hy] at bj
        cases e1 : Nat.beq i1 j with
        | true =>
          have t1 : i1 = j := Found.Pnp2.beq_eq _ _ e1
          have n2 : i2 = j -> False := fun t => n12 (t1.trans t.symm)
          rw [t1, bj, blk_other k (m1 + 1) c' j i2 y h2 n2] at eb
          -- W k c j i = W k c' j i2
          cases e2 : Nat.beq i2 i with
          | false => exact tag_ne k c c' j j i i2 (m1 + 1) hm hi.1 h2 (fun t => ne_of_beq _ _ e2 t.symm) eb
          | true =>
            have t2 : i2 = i := Found.Pnp2.beq_eq _ _ e2
            rw [t2] at eb
            have s := (app_eq _ _ _ _ rfl eb).2
            have s' : seg c k p = seg c' k p := by
              have u : seg c k (idx j i) = seg c' k (idx j i) := s
              rw [hi.2.2] at u
              exact u
            exact hp.2 s'
        | false =>
          have n1 : i1 = j -> False := ne_of_beq _ _ e1
          rw [blk_other k (m1 + 1) c' j i1 y h1 n1] at eb
          cases e2 : Nat.beq i2 j with
          | true =>
            have t2 : i2 = j := Found.Pnp2.beq_eq _ _ e2
            rw [t2, bj] at eb
            cases e3 : Nat.beq i1 i with
            | false => exact tag_ne k c' c j j i1 i (m1 + 1) hm h1 hi.1 (ne_of_beq _ _ e3) eb
            | true =>
              have t3 : i1 = i := Found.Pnp2.beq_eq _ _ e3
              rw [t3] at eb
              have s := (app_eq _ _ _ _ rfl eb).2
              have s' : seg c' k p = seg c k p := by
                have u : seg c' k (idx j i) = seg c k (idx j i) := s
                rw [hi.2.2] at u
                exact u
              exact hp.2 s'.symm
          | false =>
            rw [blk_other k (m1 + 1) c' j i2 y h2 (ne_of_beq _ _ e2)] at eb
            exact tag_ne k c' c' j j i1 i2 (m1 + 1) hm h1 h2 n12 eb
      rw [hfalse, htrue] at e
      exact Bool.noConfusion e

/-! ## The bound -/

def mapS (k m j : Nat) : List (List Bool) -> List (Nat -> Bool)
  | [] => []
  | c :: L => sfix k m c j :: mapS k m j L

theorem len_mapS (k m j : Nat) : forall L, (mapS k m j L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (len_mapS k m j L)

theorem mem_mapS (k m j : Nat) (s : Nat -> Bool) : forall L, s ∈ mapS k m j L -> Exists fun c => InL c L /\ s = sfix k m c j
  | [], h => by cases h
  | c :: L, h => by
    cases h with
    | head => exact Exists.intro c (And.intro (Or.inl rfl) rfl)
    | tail _ h2 =>
      cases mem_mapS k m j s L h2 with
      | intro c' hc => exact Exists.intro c' (And.intro (Or.inr hc.1) hc.2)

theorem pw_mapS (k m1 : Nat) (F : Fb) (hF : forall a, evb a F = edB a (k + k) (m1 + 1)) (hm : m1 + 1 <= 2 ^ k)
    (j : Nat) (hj : j < m1 + 1) : forall L : List (List Bool), Found.Pnp17.Nodup L ->
    (forall c, InL c L -> c.length = k * m1) -> Pw (DiffSub (Yb (k + k) j) F) (mapS k (m1 + 1) j L)
  | [], _, _ => True.intro
  | c :: L, hd, hl => by
    have hd0 : (forall y, InL y L -> Found.Pnp17.eqL c y = false) /\ Found.Pnp17.Nodup L := hd
    refine And.intro (fun s hs => ?_) (pw_mapS k m1 F hF hm j hj L hd0.2 (fun c' h' => hl c' (Or.inr h')))
    cases mem_mapS k (m1 + 1) j s L hs with
    | intro c' hc =>
      rw [hc.2]
      refine sub_diff k m1 F hF hm j hj c c' (hl c (Or.inl rfl)) (hl c' (Or.inr hc.1)) (fun e => ?_)
      have t := hd0.1 c' hc.1
      rw [e, Found.Pnp17.eqL_refl] at t
      exact Bool.noConfusion t

/-- Nechiporuk's bound for element distinctness. -/
theorem ed_lower (k m1 t : Nat) (F : Fb) (hF : forall a, evb a F = edB a (k + k) (m1 + 1)) (hm : m1 + 1 <= 2 ^ k)
    (hbig : 4 * 16 ^ t < pow2 (k * m1)) : (m1 + 1) * (t + 1) <= lvb F := by
  refine nechiporuk (k + k) (m1 + 1) t F (fun j => mapS k (m1 + 1) j (allBits (k * m1))) (fun j hj => ?_) (fun j _ => ?_)
  · exact pw_mapS k m1 F hF hm j hj (allBits (k * m1)) (Found.Pnp17.nodup_allBits _) (fun c h => allBits_len _ c h)
  · show 4 * 16 ^ t < (mapS k (m1 + 1) j (allBits (k * m1))).length
    rw [len_mapS, Found.Pnp9.length_allBits]
    exact hbig

theorem pow2_t : forall t, 8 * 16 ^ t <= pow2 (4 * t + 3)
  | 0 => Nat.le_refl 8
  | t + 1 => by
    show 8 * (16 ^ t * 16) <= pow2 (4 * t + 3 + 4)
    rw [Found.Owf5.pow2_add]
    have e : 8 * (16 ^ t * 16) = 8 * 16 ^ t * 16 := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_right 16 (pow2_t t)

theorem ed_lower_t (k m1 t : Nat) (F : Fb) (hF : forall a, evb a F = edB a (k + k) (m1 + 1)) (hm : m1 + 1 <= 2 ^ k)
    (ht : 4 * t + 3 <= k * m1) : (m1 + 1) * (t + 1) <= lvb F := by
  refine ed_lower k m1 t F hF hm (Nat.lt_of_lt_of_le ?_ (Nat.le_trans (pow2_t t) (Found.Owf5.pow2_mono _ _ ht)))
  have p : 1 <= 16 ^ t := Found.Pnp221.pos_pow 16 (Nat.le_of_ble_eq_true rfl) t
  have e : 8 * 16 ^ t = 4 * 16 ^ t + 4 * 16 ^ t := by lib_nat
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 4).symm) (Nat.mul_le_mul_left 4 p)))) (Nat.le_refl _)

end Found.Pnp232

#print axioms Found.Pnp232.blk_other
#print axioms Found.Pnp232.sub_diff
#print axioms Found.Pnp232.pw_mapS
#print axioms Found.Pnp232.ed_lower
#print axioms Found.Pnp232.ed_lower_t
