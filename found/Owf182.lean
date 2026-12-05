/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 182. found/Owf182 -- the size of the Goldreich--Levin token stream, and the stream
  result with the predictor matched only on short queries (T332L, the Goldreich--Levin law, 15).

    * xorL_len, eU_len, mk_len: lengths;
    * votes_len, bit_len, blocks_len, allD_len, prodL_len, glStream_len: the stream length is
      |splits (2 (n + 1))| * 2^l-many pairs times (n (|sel l| + 2) + 1);
    * votes_in, bit_in, blocks_in, allD_in, glStream_in: every query has length at most n
      (mapped by Wq) and every counter value is |sel l| + 1;
    * gl_streamE: when pb (Wq r) = P r for every r of length at most n and some split and guess
      give a candidate passing ok, the interpreter returns such a candidate itself.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf181

namespace Found.Owf182

open Found.Pnp8 (allBits InL)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (splits blk)
open Found.Owf19 (ip xorL)
open Found.Owf20 (rT zs len_zs)
open Found.Owf24 (sel)
open Found.Owf25 (eU ones maj mk cand)
open Found.Owf168 (Tok interp votesD bitD blocksD candD allD glBit glCand glStream prodL mapP appP blk_bit mem_prodL)
open Found.Owf179 (first_eq)
open Found.Owf181 (TokIn AllIn)

theorem xorL_len : forall (a b : List Bool), (xorL a b).length <= b.length
  | [], [] => Nat.le_refl _
  | [], _ :: _ => Nat.zero_le _
  | _ :: _, [] => Nat.le_refl _
  | _ :: s, _ :: r => Nat.succ_le_succ (xorL_len s r)

theorem eU_len : forall (n i : Nat), (eU n i).length = n
  | 0, _ => rfl
  | n + 1, 0 => congrArg Nat.succ (len_zs n)
  | n + 1, i + 1 => congrArg Nat.succ (eU_len n i)

theorem mk_len : forall (n : Nat) (B : Nat -> Bool), (mk B n).length = n
  | 0, _ => rfl
  | n + 1, B => congrArg Nat.succ (mk_len n (fun i => B (i + 1)))

/-! ## Lengths -/

theorem votes_len (Q : List Bool -> List Bool) (c : List Bool -> Bool) (rest : List Tok) :
    forall ts : List (List Bool), (votesD Q c ts rest).length = ts.length + rest.length
  | [] => (Nat.zero_add _).symm
  | _ :: ts => by
    show (votesD Q c ts rest).length + 1 = ts.length + 1 + rest.length
    rw [votes_len Q c rest ts, Nat.add_assoc, Nat.add_comm rest.length 1, Nat.add_assoc]

theorem bit_len (S : Nat) (ts : List (List Bool)) (Q : List Bool -> List Bool) (c : List Bool -> Bool) (rest : List Tok) :
    (bitD S ts Q c rest).length = (ts.length + 2) + rest.length := by
  show (votesD Q c ts (Tok.eb :: rest)).length + 1 = _
  rw [votes_len]
  show ts.length + (rest.length + 1) + 1 = _
  generalize ts.length = a
  generalize rest.length = b
  lib_nat

theorem blocks_len (A : Nat) (rest : List Tok) : forall (n : Nat) (F : Nat -> List Tok -> List Tok),
    (forall i r, (F i r).length = A + r.length) -> (blocksD F n rest).length = n * A + rest.length
  | 0, _, _ => by
    show rest.length = 0 * A + rest.length
    rw [Nat.zero_mul, Nat.zero_add]
  | n + 1, F, hF => by
    show (F 0 (blocksD (fun i => F (i + 1)) n rest)).length = (n + 1) * A + rest.length
    rw [hF, blocks_len A rest n (fun i => F (i + 1)) (fun i => hF (i + 1)), Nat.succ_mul]
    generalize n * A = a
    generalize rest.length = b
    lib_nat

theorem allD_len {α : Type} (A n : Nat) (G : α -> Nat -> List Tok -> List Tok)
    (hG : forall a i r, (G a i r).length = A + r.length) :
    forall as : List α, (allD G n as).length = as.length * (n * A + 1)
  | [] => (Nat.zero_mul _).symm
  | a :: as => by
    show (blocksD (G a) n (Tok.ec :: allD G n as)).length = (as.length + 1) * (n * A + 1)
    rw [blocks_len A _ n (G a) (hG a)]
    show n * A + ((allD G n as).length + 1) = _
    rw [allD_len A n G hG as, Nat.succ_mul]
    generalize as.length * (n * A + 1) = a
    generalize n * A = b
    lib_nat

theorem mapP_len (k : Nat × Nat) : forall gs : List (List Bool), (mapP k gs).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg Nat.succ (mapP_len k gs)

theorem appP_len (m : List ((Nat × Nat) × List Bool)) :
    forall l, (appP l m).length = l.length + m.length
  | [] => (Nat.zero_add _).symm
  | _ :: l => by
    show (appP l m).length + 1 = l.length + 1 + m.length
    rw [appP_len m l, Nat.add_assoc, Nat.add_comm m.length 1, Nat.add_assoc]

theorem prodL_len (gs : List (List Bool)) : forall ks : List (Nat × Nat), (prodL ks gs).length = ks.length * gs.length
  | [] => (Nat.zero_mul _).symm
  | k :: ks => by
    show (appP (mapP k gs) (prodL ks gs)).length = (ks.length + 1) * gs.length
    rw [appP_len, mapP_len, prodL_len gs ks, Nat.succ_mul, Nat.add_comm]

theorem glStream_len (Wq : List Bool -> List Bool) (n l : Nat) (seeds : List Bool) :
    (glStream Wq n l seeds).length =
      ((splits ((1 + 1) * (n + 1))).length * (allBits l).length) * (n * ((sel l).length + 2) + 1) := by
  show (allD (glCand Wq n l seeds) n (prodL (splits ((1 + 1) * (n + 1))) (allBits l))).length = _
  rw [allD_len ((sel l).length + 2) n (glCand Wq n l seeds) (fun a i r => bit_len (count (fun _ => true) (sel l)) (sel l)
    (fun t => Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i))) (fun t => ip t a.2) r), prodL_len]

/-! ## Sizes of the tokens -/

theorem votes_in (X : Nat) (Q : List Bool -> List Bool) (c : List Bool -> Bool) (rest : List Tok)
    (hQ : forall t, (Q t).length <= X) (hr : AllIn X rest) :
    forall ts : List (List Bool), AllIn X (votesD Q c ts rest)
  | [] => hr
  | t :: ts => And.intro (hQ t) (votes_in X Q c rest hQ hr ts)

theorem bit_in (X S : Nat) (ts : List (List Bool)) (Q : List Bool -> List Bool) (c : List Bool -> Bool)
    (rest : List Tok) (hS : S + 1 <= X) (hQ : forall t, (Q t).length <= X) (hr : AllIn X rest) :
    AllIn X (bitD S ts Q c rest) :=
  And.intro hS (votes_in X Q c (Tok.eb :: rest) hQ (And.intro True.intro hr) ts)

theorem blocks_in (X : Nat) (rest : List Tok) (hr : AllIn X rest) : forall (n : Nat) (F : Nat -> List Tok -> List Tok),
    (forall i r, AllIn X r -> AllIn X (F i r)) -> AllIn X (blocksD F n rest)
  | 0, _, _ => hr
  | n + 1, F, hF => hF 0 _ (blocks_in X rest hr n (fun i => F (i + 1)) (fun i => hF (i + 1)))

theorem allD_in {α : Type} (X n : Nat) (G : α -> Nat -> List Tok -> List Tok)
    (hG : forall a i r, AllIn X r -> AllIn X (G a i r)) : forall as : List α, AllIn X (allD G n as)
  | [] => True.intro
  | a :: as => blocks_in X (Tok.ec :: allD G n as) (And.intro True.intro (allD_in X n G hG as)) n (G a) (hG a)

theorem glStream_in (X : Nat) (Wq : List Bool -> List Bool) (n l : Nat) (seeds : List Bool)
    (hW : forall r, r.length <= n -> (Wq r).length <= X) (hS : count (fun _ => true) (sel l) + 1 <= X) :
    AllIn X (glStream Wq n l seeds) := by
  refine allD_in X n (glCand Wq n l seeds) ?_ _
  intro a i r hr
  exact bit_in X (count (fun _ => true) (sel l)) (sel l)
    (fun t => Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i))) (fun t => ip t a.2) r hS
    (fun t => hW _ (Nat.le_trans (xorL_len _ _) (Nat.le_of_eq (eU_len n i)))) hr

/-! ## The result of the stream -/

theorem gl_streamE (pb ok : List Bool -> Bool) (Wq : List Bool -> List Bool) (P : List Bool -> Bool) (n : Nat)
    (hP : forall r, r.length <= n -> pb (Wq r) = P r) (l : Nat) (seeds k0 : List Bool)
    (hex : Exists fun k : Nat × Nat => k ∈ splits ((1 + 1) * (n + 1)) /\ Exists fun g : List Bool =>
      InL g (allBits l) /\ ok (cand n P l (blk (n * l) k.1 seeds) g) = true) :
    Exists fun a : (Nat × Nat) × List Bool =>
      interp pb ok (glStream Wq n l seeds) k0 [] = cand n P l (blk (n * l) a.1.1 seeds) a.2 /\
        ok (cand n P l (blk (n * l) a.1.1 seeds) a.2) = true := by
  have r := first_eq pb ok (glCand Wq n l seeds) n (fun a => cand n P l (blk (n * l) a.1.1 seeds) a.2) ?_
    (prodL (splits ((1 + 1) * (n + 1))) (allBits l)) k0 ?_
  · cases r with
    | intro a ha => exact Exists.intro a ha.2
  · intro a
    refine Exists.intro (maj n P l (blk (n * l) a.1.1 seeds) a.2) (And.intro rfl ?_)
    intro i r k cb
    cases blk_bit pb ok (count (fun _ => true) (sel l)) (sel l)
        (fun t => Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i))) (fun t => ip t a.2) r k cb with
    | intro k' hk =>
      refine Exists.intro k' (hk.trans ?_)
      have e : sumL (fun t => bv (xb (pb (Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i)))) (ip t a.2))) (sel l) =
          ones n P l (blk (n * l) a.1.1 seeds) a.2 i :=
        sumL_congr _ _ (fun t => by
          rw [hP _ (Nat.le_trans (xorL_len _ _) (Nat.le_of_eq (eU_len n i)))]) (sel l)
      rw [e]
      rfl
  · cases hex with
    | intro k hk =>
      cases hk.2 with
      | intro g hg =>
        exact Exists.intro (k, g) (And.intro (mem_prodL k g _ hg.1 _ hk.1) hg.2)

end Found.Owf182

#print axioms Found.Owf182.mk_len
#print axioms Found.Owf182.glStream_len
#print axioms Found.Owf182.glStream_in
#print axioms Found.Owf182.gl_streamE
