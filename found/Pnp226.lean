/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 226. found/Pnp226 -- from a restriction with a free variable in every block to a
  formula for the table (O1 route, towards Andreev's bound).

    * cnt_rngFrom, blk_disj: the blocks have no repetitions and are pairwise disjoint;
    * fI, fI_ok: the first variable of a block that is still free;
    * tgt, tgt_c, tgt_v: variable sel j goes to the new variable j (with a polarity), the
      others to the constant false;
    * to_table: if Gx computes fT k p at the block parities of mix V b0 a, and every block
      j < k keeps a free variable in V, then some formula H of Pnp1 computes fT k p on the
      first k variables with gates H <= lv Gx.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp225

namespace Found.Pnp226

open Found.Owf2 (bv)
open Found.Pnp1 (Fm ev gates read)
open Found.Pnp191 (fT)
open Found.Pnp212 (G evG lv)
open Found.Pnp213 (cl sz cl_ev cl_lv cl_clean)
open Found.Pnp215 (cntL)
open Found.Pnp216 (mix cntL_cons cnt_of_mem)
open Found.Pnp220 (memB)
open Found.Pnp224 (Tg sub val ev_sub lv_sub toFm ev_toFm gates_toFm xr parL parL_change)
open Found.Pnp225 (rngFrom blk pv mem_rngFrom)

/-! ## Blocks -/

theorem cnt_rngFrom_lt (v : Nat) : forall (n s : Nat), v < s -> cntL v (rngFrom s n) = 0
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [show rngFrom s (n + 1) = s :: rngFrom (s + 1) n from rfl, cntL_cons,
      Found.Pnp2.beq_false_of_ne v s (fun e => by rw [e] at h; exact Nat.lt_irrefl s h),
      cnt_rngFrom_lt v n (s + 1) (Nat.lt_succ_of_lt h)]
    rfl

theorem cnt_rngFrom (v : Nat) : forall (n s : Nat), v ∈ rngFrom s n -> cntL v (rngFrom s n) = 1
  | 0, _, h => by cases h
  | n + 1, s, h => by
    rw [show rngFrom s (n + 1) = s :: rngFrom (s + 1) n from rfl, cntL_cons]
    have hm := mem_rngFrom v (n + 1) s h
    cases Nat.lt_or_ge s v with
    | inl hlt =>
      rw [Found.Pnp217.beq_lt s v hlt]
      have hv : v ∈ rngFrom (s + 1) n := by
        cases h with
        | head => exact absurd hlt (Nat.lt_irrefl _)
        | tail _ h2 => exact h2
      rw [cnt_rngFrom v n (s + 1) hv]
      rfl
    | inr hge =>
      have vs : v = s := Nat.le_antisymm hge hm.1
      rw [vs, Found.Pnp213.beq_self, cnt_rngFrom_lt s n (s + 1) (Nat.lt_succ_self s)]
      rfl

theorem blk_disj (m i j v : Nat) (hi : v ∈ blk m i) (hj : v ∈ blk m j) : i = j := by
  have a := mem_rngFrom v m (i * m) hi
  have b := mem_rngFrom v m (j * m) hj
  have side : forall i j, i * m <= v -> v < i * m + m -> j * m <= v -> v < j * m + m -> i < j -> False :=
    fun i j _ h2 h3 _ hl => by
      have t : i * m + m <= j * m := by
        have e : (i + 1) * m = i * m + m := by lib_nat
        rw [← e]
        exact Nat.mul_le_mul_right m hl
      exact Nat.lt_irrefl v (Nat.lt_of_lt_of_le h2 (Nat.le_trans t h3))
  cases Nat.lt_or_ge i j with
  | inl h => exact absurd h (side i j a.1 a.2 b.1 b.2)
  | inr h =>
    cases Nat.lt_or_ge j i with
    | inl h' => exact absurd h' (side j i b.1 b.2 a.1 a.2)
    | inr h' => exact Nat.le_antisymm h' h

theorem memB_mem (i : Nat) : forall B : List Nat, memB i B = true -> i ∈ B
  | [], h => Bool.noConfusion h
  | b :: B, h => by
    have h' : (Nat.beq i b || memB i B) = true := h
    cases Found.Pnp212.or_true_cases _ _ h' with
    | inl h1 =>
      rw [Found.Pnp2.beq_eq i b h1]
      exact List.Mem.head B
    | inr h1 => exact List.Mem.tail b (memB_mem i B h1)

/-! ## The first free variable of a block -/

def fI (V : List Nat) : List Nat -> Nat
  | [] => 0
  | b :: B => cond (Nat.beq (cntL b V) 0) (fI V B) b

theorem fI_ok (V : List Nat) (i : Nat) (hi : 1 <= cntL i V) : forall B : List Nat, i ∈ B ->
    fI V B ∈ B /\ 1 <= cntL (fI V B) V
  | [], h => by cases h
  | b :: B, h => by
    show cond (Nat.beq (cntL b V) 0) (fI V B) b ∈ b :: B /\ 1 <= cntL (cond (Nat.beq (cntL b V) 0) (fI V B) b) V
    cases e : Nat.beq (cntL b V) 0 with
    | false =>
      refine And.intro (List.Mem.head B) ?_
      show 1 <= cntL b V
      cases e2 : cntL b V with
      | zero => rw [e2] at e; exact Bool.noConfusion e
      | succ c => exact Nat.succ_le_succ (Nat.zero_le c)
    | true =>
      have b0 : cntL b V = 0 := Found.Pnp2.beq_eq _ _ e
      cases h with
      | head =>
        rw [b0] at hi
        exact absurd hi (Nat.not_succ_le_zero 0)
      | tail _ h2 =>
        have t := fI_ok V i hi B h2
        exact And.intro (List.Mem.tail b t.1) t.2

/-! ## Targets -/

def tgt (sel : Nat -> Nat) (pol : Nat -> Bool) (v : Nat) (j : Nat) : Nat -> Tg
  | 0 => .c false
  | n + 1 => cond (Nat.beq v (sel j)) (.v j (pol j)) (tgt sel pol v (j + 1) n)

theorem tgt_c (sel : Nat -> Nat) (pol : Nat -> Bool) (v : Nat) : forall (n j : Nat),
    (forall i, j <= i -> i < j + n -> v = sel i -> False) -> tgt sel pol v j n = .c false
  | 0, _, _ => rfl
  | n + 1, j, h => by
    show cond (Nat.beq v (sel j)) (Tg.v j (pol j)) (tgt sel pol v (j + 1) n) = .c false
    rw [Found.Pnp2.beq_false_of_ne v (sel j) (h j (Nat.le_refl j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.succ_le_succ (Nat.le_add_right j n))))]
    exact tgt_c sel pol v n (j + 1) (fun i h1 h2 h3 => h i (Nat.le_of_succ_le h1)
      (by have e : j + 1 + n = j + (n + 1) := by lib_nat
          rw [← e]; exact h2) h3)

theorem tgt_v (sel : Nat -> Nat) (pol : Nat -> Bool) (j0 K : Nat)
    (hd : forall i, i < K -> sel i = sel j0 -> i = j0) : forall (n j : Nat), j + n = K -> j <= j0 -> j0 < j + n ->
    tgt sel pol (sel j0) j n = .v j0 (pol j0)
  | 0, j, _, h1, h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl j)
  | n + 1, j, hK, h1, h2 => by
    show cond (Nat.beq (sel j0) (sel j)) (Tg.v j (pol j)) (tgt sel pol (sel j0) (j + 1) n) = .v j0 (pol j0)
    have jK : j < K := by rw [← hK]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.succ_le_succ (Nat.le_add_right j n))
    cases e : Nat.beq (sel j0) (sel j) with
    | true =>
      have t := hd j jK (Found.Pnp2.beq_eq _ _ e).symm
      rw [t]
      rfl
    | false =>
      have ne : (j = j0) -> False := fun t => by
        rw [t, Found.Pnp213.beq_self] at e
        exact Bool.noConfusion e
      have h1' : j + 1 <= j0 := by
        cases Nat.lt_or_ge j j0 with
        | inl l => exact l
        | inr g => exact absurd (Nat.le_antisymm h1 g) ne
      have e2 : j + 1 + n = j + (n + 1) := by lib_nat
      exact tgt_v sel pol j0 K hd n (j + 1) (by rw [e2]; exact hK) h1' (by rw [e2]; exact h2)

/-! ## From the restriction to the table -/

theorem pv_read (m : Nat) (W z : Nat -> Bool) : forall (n j : Nat), (forall i, j <= i -> i < j + n -> parL W (blk m i) = z i) ->
    pv m W j n = read z j n
  | 0, _, _ => rfl
  | n + 1, j, h => by
    show parL W (blk m j) :: pv m W (j + 1) n = z j :: read z (j + 1) n
    have e : j + 1 + n = j + (n + 1) := by lib_nat
    rw [h j (Nat.le_refl j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.succ_le_succ (Nat.le_add_right j n))),
      pv_read m W z n (j + 1) (fun i h1 h2 => h i (Nat.le_of_succ_le h1) (by rw [← e]; exact h2))]

theorem to_table (k m : Nat) (p : List Bool) (Gx : G) (V : List Nat) (b0 : Nat -> Bool)
    (hsem : forall a, evG a Gx = fT k p (pv m (mix V b0 a) 0 k))
    (hn : forall j, cntL j V <= 1)
    (halive : forall j, j < k -> Exists fun i => 1 <= cntL i V /\ i ∈ blk m j) :
    Exists fun H : Fm => (forall z, ev z H = fT k p (read z 0 k)) /\ gates H <= lv Gx := by
  let sel : Nat -> Nat := fun j => fI V (blk m j)
  let A0 : Nat -> Bool := mix V b0 (fun _ => false)
  let pol : Nat -> Bool := fun j => !(parL A0 (blk m j))
  let tau : Nat -> Tg := fun v => tgt sel pol v 0 k
  have hsel : forall j, j < k -> sel j ∈ blk m j /\ 1 <= cntL (sel j) V := fun j hj => by
    cases halive j hj with
    | intro i hi => exact fI_ok V i hi.1 (blk m j) hi.2
  have hd : forall i j, i < k -> j < k -> sel i = sel j -> i = j := fun i j hi hj e => by
    have a := (hsel i hi).1
    have b := (hsel j hj).1
    rw [e] at a
    exact blk_disj m i j (sel j) a b
  let Y := sub tau Gx
  refine Exists.intro (toFm (cl (sz Y) Y)) (And.intro ?_ ?_)
  · intro z
    rw [ev_toFm, cl_ev, ev_sub, hsem]
    have hpv : pv m (mix V b0 (val tau z)) 0 k = read z 0 k := by
      refine pv_read m _ z k 0 (fun j _ hj => ?_)
      rw [Nat.zero_add] at hj
      have sj := hsel j hj
      have c1 : cntL (sel j) V = 1 := Nat.le_antisymm (hn _) sj.2
      have hcb : cntL (sel j) (blk m j) = 1 := cnt_rngFrom (sel j) m (j * m) sj.1
      have hside : forall v, v ∈ blk m j -> (v = sel j -> False) -> mix V b0 (val tau z) v = A0 v := fun v hv hvs => by
        have tc : tgt sel pol v 0 k = .c false := tgt_c sel pol v k 0 (fun i _ hi e => by
          rw [Nat.zero_add] at hi
          have a := (hsel i hi).1
          rw [← e] at a
          have ij := blk_disj m i j v a hv
          rw [ij] at e
          exact hvs e)
        show cond (Nat.beq (cntL v V) 0) (b0 v) (val tau z v) = cond (Nat.beq (cntL v V) 0) (b0 v) false
        have hv0 : val tau z v = false := by
          show (match tgt sel pol v 0 k with | .v j f => cond f (z j) (!(z j)) | .c x => x) = false
          rw [tc]
        rw [hv0]
      rw [parL_change _ A0 (sel j) (blk m j) hcb hside]
      have tv : tgt sel pol (sel j) 0 k = .v j (pol j) :=
        tgt_v sel pol j k (fun i hi e => hd i j hi hj e) k 0 (Nat.zero_add k) (Nat.zero_le j) (by rw [Nat.zero_add]; exact hj)
      have Ws : mix V b0 (val tau z) (sel j) = cond (pol j) (z j) (!(z j)) := by
        show cond (Nat.beq (cntL (sel j) V) 0) (b0 (sel j)) (val tau z (sel j)) = _
        rw [c1]
        show (match tgt sel pol (sel j) 0 k with | .v j f => cond f (z j) (!(z j)) | .c x => x) = _
        rw [tv]
      have As : A0 (sel j) = false := by
        show cond (Nat.beq (cntL (sel j) V) 0) (b0 (sel j)) false = false
        rw [c1]
        rfl
      rw [Ws, As]
      show xr (xr (cond (!(parL A0 (blk m j))) (z j) (!(z j))) false) (parL A0 (blk m j)) = z j
      cases parL A0 (blk m j) <;> cases z j <;> rfl
    rw [hpv]
  · exact Nat.le_trans (gates_toFm _ (cl_clean (sz Y) Y (Nat.le_refl _)))
      (Nat.le_trans (cl_lv (sz Y) Y) (lv_sub tau Gx))

end Found.Pnp226

#print axioms Found.Pnp226.cnt_rngFrom
#print axioms Found.Pnp226.blk_disj
#print axioms Found.Pnp226.fI_ok
#print axioms Found.Pnp226.tgt_c
#print axioms Found.Pnp226.tgt_v
#print axioms Found.Pnp226.pv_read
#print axioms Found.Pnp226.to_table
