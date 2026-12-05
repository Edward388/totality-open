/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 168. found/Owf168 -- the token stream of the Goldreich--Levin decoder (T332L, the
  Goldreich--Levin law, 1).

  The decoder is an interpreter of a token stream fixed by its advice: a query token q w c asks
  the predictor bit pb w and, when pb w xor c holds, removes two marks from a counter; h m sets
  the counter to m marks; eb pushes "counter empty" onto the candidate; ec tests the candidate
  (ok) and either returns it or starts a new one.
    * Tok, interp: the tokens and their meaning;
    * it2_nil: m marks are gone after o double removals exactly when m <= o + o;
    * votesD, blk_bit: a block h (S + 1), queries, eb pushes the majority bit Nat.blt S (o + o);
    * blocksD, blocks_run: n blocks push the bits 0, ..., n - 1 (the candidate mk B n);
    * prodL, mem_prodL: the list of (split, guess) pairs;
    * allD, first_ok: a stream of candidates returns a candidate passing ok when one passes;
    * gl_stream: for the Goldreich--Levin candidates (Owf25.cand) the stream returns a passing
      candidate whenever some split and guess give one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf167

namespace Found.Owf168

open Found.Pnp8 (allBits InL)
open Found.Pnp20 (revApp)
open Found.Pnp23 (tr)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_congr)
open Found.Owf14 (splits blk)
open Found.Owf19 (ip xorL)
open Found.Owf20 (rT)
open Found.Owf24 (sel)
open Found.Owf25 (eU ones maj mk cand)
open Found.Owf125 (rev_rev)

inductive Tok where
  | q : List Bool -> Bool -> Tok
  | h : Nat -> Tok
  | eb : Tok
  | ec : Tok

def tl2 : List Bool -> List Bool
  | [] => []
  | [_] => []
  | _ :: _ :: l => l

def isNil : List Bool -> Bool
  | [] => true
  | _ :: _ => false

def interp (pb ok : List Bool -> Bool) : List Tok -> List Bool -> List Bool -> List Bool
  | [], _, _ => []
  | Tok.q w c :: t, k, cb => interp pb ok t (cond (xb (pb w) c) (tl2 k) k) cb
  | Tok.h m :: t, _, cb => interp pb ok t (tr m) cb
  | Tok.eb :: t, k, cb => interp pb ok t k (isNil k :: cb)
  | Tok.ec :: t, k, cb => cond (ok (revApp cb [])) (revApp cb []) (interp pb ok t k [])

def it2 : Nat -> List Bool -> List Bool
  | 0, k => k
  | o + 1, k => it2 o (tl2 k)

theorem two_add (o : Nat) : (o + 1) + (o + 1) = (o + o) + 1 + 1 := by
  rw [Nat.add_succ (o + 1) o, Nat.succ_add o o]

theorem it2_nil : forall (o m : Nat), isNil (it2 o (tr m)) = Nat.ble m (o + o)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | o + 1, 0 => by
    show isNil (it2 o (tr 0)) = Nat.ble 0 ((o + 1) + (o + 1))
    rw [it2_nil o 0]
    rfl
  | o + 1, 1 => by
    show isNil (it2 o (tr 0)) = Nat.ble 1 ((o + 1) + (o + 1))
    rw [it2_nil o 0, two_add]
    rfl
  | o + 1, m + 2 => by
    show isNil (it2 o (tr m)) = Nat.ble (m + 2) ((o + 1) + (o + 1))
    rw [it2_nil o m, two_add]
    rfl

theorem it2_bv (A : Nat) (b : Bool) (k : List Bool) : it2 A (cond b (tl2 k) k) = it2 (A + bv b) k := by
  cases b with
  | false => rfl
  | true => rfl

/-! ## Vote blocks -/

def votesD (Q : List Bool -> List Bool) (c : List Bool -> Bool) : List (List Bool) -> List Tok -> List Tok
  | [], rest => rest
  | t :: ts, rest => Tok.q (Q t) (c t) :: votesD Q c ts rest

theorem votes_run (pb ok : List Bool -> Bool) (Q : List Bool -> List Bool) (c : List Bool -> Bool) (rest : List Tok)
    (cb : List Bool) : forall (ts : List (List Bool)) (k : List Bool),
    interp pb ok (votesD Q c ts rest) k cb =
      interp pb ok rest (it2 (sumL (fun t => bv (xb (pb (Q t)) (c t))) ts) k) cb
  | [], _ => rfl
  | t :: ts, k => by
    show interp pb ok (votesD Q c ts rest) (cond (xb (pb (Q t)) (c t)) (tl2 k) k) cb = _
    rw [votes_run pb ok Q c rest cb ts _, it2_bv]
    rfl

def bitD (S : Nat) (ts : List (List Bool)) (Q : List Bool -> List Bool) (c : List Bool -> Bool) (rest : List Tok) :
    List Tok :=
  Tok.h (S + 1) :: votesD Q c ts (Tok.eb :: rest)

theorem blk_bit (pb ok : List Bool -> Bool) (S : Nat) (ts : List (List Bool)) (Q : List Bool -> List Bool)
    (c : List Bool -> Bool) (rest : List Tok) (k cb : List Bool) :
    Exists fun k' => interp pb ok (bitD S ts Q c rest) k cb =
      interp pb ok rest k' (Nat.blt S (sumL (fun t => bv (xb (pb (Q t)) (c t))) ts +
        sumL (fun t => bv (xb (pb (Q t)) (c t))) ts) :: cb) := by
  refine Exists.intro (it2 (sumL (fun t => bv (xb (pb (Q t)) (c t))) ts) (tr (S + 1))) ?_
  show interp pb ok (votesD Q c ts (Tok.eb :: rest)) (tr (S + 1)) cb = _
  rw [votes_run]
  show interp pb ok rest _ (isNil (it2 _ (tr (S + 1))) :: cb) = _
  rw [it2_nil]
  rfl

/-! ## Candidates -/

def blocksD (F : Nat -> List Tok -> List Tok) : Nat -> List Tok -> List Tok
  | 0, rest => rest
  | n + 1, rest => F 0 (blocksD (fun i => F (i + 1)) n rest)

theorem blocks_run (pb ok : List Bool -> Bool) (rest : List Tok) : forall (n : Nat) (F : Nat -> List Tok -> List Tok)
    (B : Nat -> Bool), (forall i r k cb, Exists fun k' => interp pb ok (F i r) k cb = interp pb ok r k' (B i :: cb)) ->
    forall k cb, Exists fun k' => interp pb ok (blocksD F n rest) k cb = interp pb ok rest k' (revApp (mk B n) cb)
  | 0, _, _, _, k, _ => Exists.intro k rfl
  | n + 1, F, B, hF, k, cb => by
    cases hF 0 (blocksD (fun i => F (i + 1)) n rest) k cb with
    | intro k1 h1 =>
      cases blocks_run pb ok rest n (fun i => F (i + 1)) (fun i => B (i + 1)) (fun i => hF (i + 1)) k1 (B 0 :: cb) with
      | intro k2 h2 =>
        exact Exists.intro k2 (h1.trans h2)

def candD (F : Nat -> List Tok -> List Tok) (n : Nat) (rest : List Tok) : List Tok := blocksD F n (Tok.ec :: rest)

def allD {α : Type} (G : α -> Nat -> List Tok -> List Tok) (n : Nat) : List α -> List Tok
  | [] => []
  | a :: as => candD (G a) n (allD G n as)

theorem first_ok {α : Type} (pb ok : List Bool -> Bool) (G : α -> Nat -> List Tok -> List Tok) (n : Nat)
    (Z : α -> List Bool)
    (hG : forall a, Exists fun B : Nat -> Bool => mk B n = Z a /\
      forall i r k cb, Exists fun k' => interp pb ok (G a i r) k cb = interp pb ok r k' (B i :: cb)) :
    forall (as : List α) (k : List Bool), (Exists fun a => a ∈ as /\ ok (Z a) = true) ->
      ok (interp pb ok (allD G n as) k []) = true
  | [], _, h => by
    cases h with
    | intro a ha => exact absurd ha.1 List.not_mem_nil
  | a :: as, k, h => by
    cases hG a with
    | intro B hB =>
      cases blocks_run pb ok (Tok.ec :: allD G n as) n (G a) B hB.2 k [] with
      | intro k' hk =>
        show ok (interp pb ok (blocksD (G a) n (Tok.ec :: allD G n as)) k []) = true
        rw [hk]
        show ok (cond (ok (revApp (revApp (mk B n) []) [])) (revApp (revApp (mk B n) []) []) (interp pb ok (allD G n as) k' [])) = true
        rw [rev_rev, hB.1]
        cases e : ok (Z a) with
        | true => exact e
        | false =>
          show ok (interp pb ok (allD G n as) k' []) = true
          cases h with
          | intro a' ha' =>
            cases ha' with
            | intro hm hz =>
              cases hm with
              | head => rw [e] at hz; exact absurd hz (fun e' => Bool.noConfusion e')
              | tail _ hm => exact first_ok pb ok G n Z hG as k' (Exists.intro a' (And.intro hm hz))

/-! ## The pairs (split, guess) -/

def mapP (k : Nat × Nat) : List (List Bool) -> List ((Nat × Nat) × List Bool)
  | [] => []
  | g :: gs => (k, g) :: mapP k gs

def appP : List ((Nat × Nat) × List Bool) -> List ((Nat × Nat) × List Bool) -> List ((Nat × Nat) × List Bool)
  | [], m => m
  | a :: l, m => a :: appP l m

def prodL : List (Nat × Nat) -> List (List Bool) -> List ((Nat × Nat) × List Bool)
  | [], _ => []
  | k :: ks, gs => appP (mapP k gs) (prodL ks gs)

theorem mem_appP_l (a : (Nat × Nat) × List Bool) (m : List ((Nat × Nat) × List Bool)) :
    forall l, a ∈ l -> a ∈ appP l m
  | [], h => absurd h List.not_mem_nil
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_appP_l a m l h')

theorem mem_appP_r (a : (Nat × Nat) × List Bool) (m : List ((Nat × Nat) × List Bool)) (h : a ∈ m) :
    forall l, a ∈ appP l m
  | [] => h
  | _ :: l => List.Mem.tail _ (mem_appP_r a m h l)

theorem mem_mapP (k : Nat × Nat) (g : List Bool) : forall gs, InL g gs -> (k, g) ∈ mapP k gs
  | [], h => absurd h (fun e => e)
  | g' :: gs, h => by
    cases h with
    | inl e => rw [e]; exact List.Mem.head _
    | inr h' => exact List.Mem.tail _ (mem_mapP k g gs h')

theorem mem_prodL (k : Nat × Nat) (g : List Bool) (gs : List (List Bool)) (hg : InL g gs) :
    forall ks, k ∈ ks -> (k, g) ∈ prodL ks gs
  | [], h => absurd h List.not_mem_nil
  | _ :: ks, h => by
    cases h with
    | head => exact mem_appP_l _ _ _ (mem_mapP k g gs hg)
    | tail _ h' => exact mem_appP_r _ _ (mem_prodL k g gs hg ks h') _

/-! ## The Goldreich--Levin stream -/

/-- The query payload Wq r stands for the predictor input on r; the block of coordinate i. -/
def glBit (Wq : List Bool -> List Bool) (n l : Nat) (s g : List Bool) (i : Nat) (rest : List Tok) : List Tok :=
  bitD (count (fun _ => true) (sel l)) (sel l) (fun t => Wq (xorL (rT n t s) (eU n i))) (fun t => ip t g) rest

def glCand (Wq : List Bool -> List Bool) (n l : Nat) (seeds : List Bool) (a : (Nat × Nat) × List Bool) :
    Nat -> List Tok -> List Tok :=
  glBit Wq n l (blk (n * l) a.1.1 seeds) a.2

def glStream (Wq : List Bool -> List Bool) (n l : Nat) (seeds : List Bool) : List Tok :=
  allD (glCand Wq n l seeds) n (prodL (splits ((1 + 1) * (n + 1))) (allBits l))

theorem gl_stream (pb ok : List Bool -> Bool) (Wq : List Bool -> List Bool) (P : List Bool -> Bool)
    (hP : forall r, pb (Wq r) = P r) (n l : Nat) (seeds k0 : List Bool)
    (hex : Exists fun k : Nat × Nat => k ∈ splits ((1 + 1) * (n + 1)) /\ Exists fun g : List Bool =>
      InL g (allBits l) /\ ok (cand n P l (blk (n * l) k.1 seeds) g) = true) :
    ok (interp pb ok (glStream Wq n l seeds) k0 []) = true := by
  refine first_ok pb ok (glCand Wq n l seeds) n (fun a => cand n P l (blk (n * l) a.1.1 seeds) a.2) ?_ _ k0 ?_
  · intro a
    refine Exists.intro (maj n P l (blk (n * l) a.1.1 seeds) a.2) (And.intro rfl ?_)
    intro i r k cb
    cases blk_bit pb ok (count (fun _ => true) (sel l)) (sel l)
        (fun t => Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i))) (fun t => ip t a.2) r k cb with
    | intro k' hk =>
      refine Exists.intro k' (hk.trans ?_)
      have e : sumL (fun t => bv (xb (pb (Wq (xorL (rT n t (blk (n * l) a.1.1 seeds)) (eU n i)))) (ip t a.2))) (sel l) =
          ones n P l (blk (n * l) a.1.1 seeds) a.2 i :=
        sumL_congr _ _ (fun t => by rw [hP]) (sel l)
      rw [e]
      rfl
  · cases hex with
    | intro k hk =>
      cases hk.2 with
      | intro g hg =>
        exact Exists.intro (k, g) (And.intro (mem_prodL k g _ hg.1 _ hk.1) hg.2)

end Found.Owf168

#print axioms Found.Owf168.it2_nil
#print axioms Found.Owf168.votes_run
#print axioms Found.Owf168.blk_bit
#print axioms Found.Owf168.blocks_run
#print axioms Found.Owf168.first_ok
#print axioms Found.Owf168.mem_prodL
#print axioms Found.Owf168.gl_stream
