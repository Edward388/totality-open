/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 122. found/Pnp122 -- the lower-bound criterion for monotone real circuits on test
  inputs (Jukna, Boolean Function Complexity, Theorems 9.17, 9.18, 9.21 in counting form;
  proof complexity ladder, step 2).

  Let a monotone real circuit C output 1 on every positive test input (list Pos) and 0 on every
  negative one (list Neg), and let 2 <= s, r. Then
    (I)  every negative input misses entirely some set of allKL (at most |C| (2r)^s sets of
         s variables), or
    (II) there is a set q of at most s - 1 variables such that every positive input hits q or
         covers some set of allKR (at most |C| (2s)^r sets of r variables).
  In counting form: |Neg| <= sum over T in allKL of #{x in Neg : x misses T}, or
  |Pos| <= #{x in Pos : x hits q} + sum over T in allKR of #{x in Pos : x covers T}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp121

namespace Found.Pnp122

open Found.Pnp65 (bv)
open Found.Pnp115 (anyL anyL_true lsum lsum_le len_lsum mem_cons_cases)
open Found.Pnp116 (allL anyL_ex mem_app_l mem_app_r)
open Found.Pnp117 (allLL allLL_mem allLL_false evCNF)
open Found.Pnp120 (apx nthA allKL allKR out_neg out_pos)
open Found.Pnp113 (Gate outV)
open Found.Pnp109 (out)

theorem anyL_false_all {α : Type} (g : α -> Bool) : forall L : List α, anyL g L = false -> forall a, a ∈ L -> g a = false
  | [], _, _, h => nomatch h
  | b :: L, h, a, ha => by
    have h' : (g b || anyL g L) = false := h
    cases e : g b with
    | true => rw [e] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e] at h'
      cases mem_cons_cases ha with
      | inl q => rw [q]; exact e
      | inr h2 => exact anyL_false_all g L h' a h2

/-- The criterion. -/
theorem criterion (s r : Nat) (C : List Gate) (Pos Neg : List (Nat -> Bool))
    (hP : forall x, x ∈ Pos -> out (outV x C) = true) (hN : forall x, x ∈ Neg -> out (outV x C) = false) :
    (forall x, x ∈ Neg -> Exists fun T => T ∈ allKL (apx s r (Pos ++ Neg) C) /\ anyL x T = false) \/
    (Exists fun q : List Nat => q ∈ (nthA (apx s r (Pos ++ Neg) C) 0).L (0, 0) /\
      forall x, x ∈ Pos -> anyL x q = true \/ Exists fun T => T ∈ allKR (apx s r (Pos ++ Neg) C) /\ allL x T = true) := by
  cases eL : (nthA (apx s r (Pos ++ Neg) C) 0).L (0, 0) with
  | nil =>
    refine Or.inl (fun x hx => ?_)
    cases e : allLL (anyL x) (allKL (apx s r (Pos ++ Neg) C)) with
    | false =>
      cases allLL_false _ _ e with
      | intro T hT => exact Exists.intro T hT
    | true =>
      have t := out_neg s r (Pos ++ Neg) x (mem_app_r x Neg Pos hx) C
        (fun T hT => allLL_mem _ _ T e hT) (hN x hx)
      rw [eL] at t
      exact Bool.noConfusion t
  | cons q rest =>
    refine Or.inr (Exists.intro q (And.intro (List.Mem.head rest) (fun x hx => ?_)))
    cases e : anyL (allL x) (allKR (apx s r (Pos ++ Neg) C)) with
    | true =>
      cases anyL_ex _ _ e with
      | intro T hT => exact Or.inr (Exists.intro T hT)
    | false =>
      have t := out_pos s r (Pos ++ Neg) x (mem_app_l x Neg Pos hx) C
        (anyL_false_all _ _ e) (hP x hx)
      rw [eL] at t
      exact Or.inl (allLL_mem _ _ q t (List.Mem.head rest))

/-! Counting. -/

theorem lsum_swap {α β : Type} (f : α -> β -> Nat) (B : List β) : forall A : List α,
    lsum (fun a => lsum (fun b => f a b) B) A = lsum (fun b => lsum (fun a => f a b) A) B
  | [] => (Found.Pnp115.lsum_zero_of _ B (fun _ _ => rfl)).symm
  | a :: A => by
    show lsum (fun b => f a b) B + lsum (fun a => lsum (fun b => f a b) B) A =
      lsum (fun b => f a b + lsum (fun a => f a b) A) B
    rw [lsum_swap f B A]
    exact (lsum_add _ _ B).symm
where
  lsum_add (g h : β -> Nat) : forall L : List β, lsum (fun b => g b + h b) L = lsum g L + lsum h L
    | [] => rfl
    | b :: L => by
      show g b + h b + lsum (fun b => g b + h b) L = (g b + lsum g L) + (h b + lsum h L)
      rw [lsum_add g h L, Found.Pnp93.add4]

theorem one_le_lsum {β : Type} (g : β -> Nat) : forall (L : List β) (b : β), b ∈ L -> 1 <= g b -> 1 <= lsum g L
  | [], _, h, _ => nomatch h
  | c :: L, b, h, hb => by
    show 1 <= g c + lsum g L
    cases mem_cons_cases h with
    | inl q => rw [<- q]; exact Nat.le_trans hb (Nat.le_add_right _ _)
    | inr h2 => exact Nat.le_trans (one_le_lsum g L b h2 hb) (Nat.le_add_left _ _)

/-- Union bound: if every x has a witness T in K with P x T, then |Xs| <= sum over T of #{x : P x T}. -/
theorem union_bound {α β : Type} (P : α -> β -> Bool) (K : List β) (Xs : List α)
    (h : forall x, x ∈ Xs -> Exists fun T => T ∈ K /\ P x T = true) :
    Xs.length <= lsum (fun T => lsum (fun x => bv (P x T)) Xs) K := by
  rw [len_lsum Xs, <- lsum_swap (fun x T => bv (P x T)) K Xs]
  refine lsum_le _ _ Xs (fun x hx => ?_)
  cases h x hx with
  | intro T hT =>
    refine one_le_lsum (fun T => bv (P x T)) K T hT.1 ?_
    show 1 <= bv (P x T)
    rw [hT.2]
    exact Nat.le_refl 1

def missB (x : Nat -> Bool) (T : List Nat) : Bool := !(anyL x T)

/-- The criterion in counting form. -/
theorem criterion_count (s r : Nat) (C : List Gate) (Pos Neg : List (Nat -> Bool))
    (hP : forall x, x ∈ Pos -> out (outV x C) = true) (hN : forall x, x ∈ Neg -> out (outV x C) = false) :
    Neg.length <= lsum (fun T => lsum (fun x => bv (missB x T)) Neg) (allKL (apx s r (Pos ++ Neg) C)) \/
    (Exists fun q : List Nat => q ∈ (nthA (apx s r (Pos ++ Neg) C) 0).L (0, 0) /\
      Pos.length <= lsum (fun x => bv (anyL x q)) Pos +
        lsum (fun T => lsum (fun x => bv (allL x T)) Pos) (allKR (apx s r (Pos ++ Neg) C))) := by
  cases criterion s r C Pos Neg hP hN with
  | inl hI =>
    refine Or.inl (union_bound missB _ Neg (fun x hx => ?_))
    cases hI x hx with
    | intro T hT =>
      refine Exists.intro T (And.intro hT.1 ?_)
      show (!(anyL x T)) = true
      rw [hT.2]
      rfl
  | inr hII =>
    cases hII with
    | intro q hq =>
      refine Or.inr (Exists.intro q (And.intro hq.1 ?_))
      -- split Pos by whether x hits q
      have hs : forall L : List (Nat -> Bool), (forall x, x ∈ L -> anyL x q = true \/
          Exists fun T => T ∈ allKR (apx s r (Pos ++ Neg) C) /\ allL x T = true) ->
          L.length <= lsum (fun x => bv (anyL x q)) L +
            lsum (fun T => lsum (fun x => bv (allL x T)) L) (allKR (apx s r (Pos ++ Neg) C)) := by
        intro L hL
        let K := allKR (apx s r (Pos ++ Neg) C)
        let P' : (Nat -> Bool) -> Option (List Nat) -> Bool := fun x o =>
          match o with
          | none => anyL x q
          | some T => allL x T
        have ub := union_bound P' (none :: Found.Pnp120.mapL some K) L (fun x hx => by
          cases hL x hx with
          | inl a => exact Exists.intro none (And.intro (List.Mem.head _) a)
          | inr b =>
            cases b with
            | intro T hT => exact Exists.intro (some T) (And.intro
                (List.Mem.tail none (Found.Pnp120.mem_mapL some T K hT.1)) hT.2))
        refine Nat.le_trans ub (Nat.le_of_eq ?_)
        show lsum (fun x => bv (anyL x q)) L + lsum (fun o => lsum (fun x => bv (P' x o)) L) (Found.Pnp120.mapL some K) = _
        congr 1
        exact lsum_map K
      exact hs Pos hq.2
where
  lsum_map {g : Option (List Nat) -> Nat} : forall K : List (List Nat),
      lsum g (Found.Pnp120.mapL some K) = lsum (fun T => g (some T)) K
    | [] => rfl
    | T :: K => congrArg (g (some T) + ·) (lsum_map K)

end Found.Pnp122

#print axioms Found.Pnp122.anyL_false_all
#print axioms Found.Pnp122.criterion
#print axioms Found.Pnp122.lsum_swap
#print axioms Found.Pnp122.one_le_lsum
#print axioms Found.Pnp122.union_bound
#print axioms Found.Pnp122.criterion_count
