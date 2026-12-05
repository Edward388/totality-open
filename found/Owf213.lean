/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 213. found/Owf213 -- the copy and hash constants of the good candidate as
  polynomials (T332L, the general generator, P5a 3).

  With LG = L G (Owf211) as a polynomial PLG and the first-hash length m1 at most
  M1 = (n + n) LG + 1 (one bit of stretch), take
      c  = cFG cf + M1 (LG cFG cf + 1),   c2 = LG c.
  Then every length condition of Owf212.cand_goodN holds, since the block output length
  LFG n + n + 1 is at most cFG cf (Owf152.FG_bound).
    * PDl, PB, PG, PL, PLG, PM1, cC, cC2: the polynomials (pe PLG n = pL n pG n by rfl);
    * lfg_le, m1_le, len_ok;
    * cand_goodP: Owf212.cand_goodN with these constants.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf212

namespace Found.Owf213

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf93 (sgI)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG kfG_le)
open Found.Owf111 (LFG)
open Found.Owf118 (realS unifS)
open Found.Owf120 (Good bl_mul)
open Found.Owf123 (lgC)
open Found.Owf152 (cFG FG_bound)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pDl pB pG pd pL)
open Found.Owf212 (encN)

def PDl : PE := .mul (.c 4) (.add .x (.c 2))
def PB : PE := .mul (.add (.mul (.c 4) .x) (.c 1)) PDl
def PG : PE := .add (.mul (.mul (.c 3) PB) .x) (.c 3)
def PL : PE := .mul (.mul (.c 18) (.mul PB PB)) PG
def PLG : PE := .mul PL PG
def PM1 : PE := .add (.mul (.add .x .x) PLG) (.c 1)
def cC (cf : PE) : PE := .add (cFG cf) (.mul PM1 (.add (.mul PLG (cFG cf)) (.c 1)))
def cC2 (cf : PE) : PE := .mul PLG (cC cf)

theorem pe_PLG (n : Nat) : pe PLG n = pL n * pG n := rfl

theorem lfg_le (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (n : Nat) : LFG (kfG lgC) f n + (n + 1) <= pe (cFG cf) n := by
  have h := FG_bound f Lf hlf cf hLf (kfG lgC) (kfG_le lgC) (Found.Owf20.zs n)
  rw [Found.Owf20.len_zs] at h
  exact h

theorem m1_le (n t m1 m2 : Nat) (ht : t + 1 = pL n * pG n) (hm : m1 + m2 = bl (n + n) (t + 1) + 1) :
    m1 <= pe PM1 n := by
  show m1 <= (n + n) * (pL n * pG n) + 1
  rw [← ht, ← bl_mul, ← hm]
  exact Nat.le_add_right m1 m2

theorem len_ok (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (n t m1 m2 : Nat) (ht : t + 1 = pL n * pG n)
    (hm : m1 + m2 = bl (n + n) (t + 1) + 1) :
    m1 * ((t + 1) * (LFG (kfG lgC) f n + (n + 1))) + m1 <= pe (cC cf) n := by
  have h1 := m1_le n t m1 m2 ht hm
  have h2 : (t + 1) * (LFG (kfG lgC) f n + (n + 1)) <= pe PLG n * pe (cFG cf) n := by
    rw [pe_PLG, ← ht]
    exact Nat.mul_le_mul_left _ (lfg_le f Lf hlf cf hLf n)
  show _ <= pe (cFG cf) n + pe PM1 n * (pe PLG n * pe (cFG cf) n + 1)
  refine Nat.le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)

theorem cand_goodP (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (D : RMN.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 : Nat),
      t + 1 = pL n * pG n -> 2 <= n -> pow2 n <= count (sgI f (kfG lgC) n) (allBits n) * pDl n ->
      Good (pL n * pG n) (sumL (gRh (pcB (RBu (FG (kfG lgC) f) n) (n + n)) (pL n * pG n)) (allBits (n + n)))
        (pL n * pG n) (pow2 (n + n)) ((n + n) * (pG n * pd n + n * pL n) + 1) n m2 ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      realS RMN encN (FG (kfG lgC) f) (LFG (kfG lgC) f) D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 n * pow2 (n + 1) <=
        unifS RMN encN (LFG (kfG lgC) f) D b n a t m1 m2 * (pe e n + 2) * pow2 n * pow2 (n + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LFG (kfG lgC) f n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (n + 1) + (pe e n + 2) * 6 * pow2 n + (t + 1) * pow2 n * pow2 (n + 1)) := by
  have hcc : forall n, pe (cFG cf) n <= pe (cC cf) n := fun n => Nat.le_add_right _ _
  have ⟨n0, h0⟩ := Found.Owf212.cand_goodN f hf Lf hlf cf hLf hw (cC cf) (cC2 cf) hcc D b e
  refine Exists.intro n0 (fun n hn a t m1 m2 ht hn2 hden hgood hm => ?_)
  have hl := len_ok f Lf hlf cf hLf n t m1 m2 ht hm
  have hc2 : forall X, X <= pe (cC cf) n -> X <= pe (cC2 cf) n := by
    intro X hX
    show X <= pe PLG n * pe (cC cf) n
    refine Nat.le_trans hX (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ ?_))
    rw [pe_PLG]
    exact Found.Owf211.one_le_LG n
  have ht1 : (t + 1) * pe (cC cf) n <= pe (cC2 cf) n := by
    show _ <= pe PLG n * pe (cC cf) n
    rw [pe_PLG, ← ht]
    exact Nat.le_refl _
  exact h0 n hn a t m1 m2 ht ht1 (hc2 _ (Nat.le_trans (Nat.le_add_right _ m1) hl))
    (hc2 _ (Nat.le_trans (Nat.le_add_left m1 _) hl)) hl hn2 hden hgood hm

end Found.Owf213

#print axioms Found.Owf213.pe_PLG
#print axioms Found.Owf213.lfg_le
#print axioms Found.Owf213.m1_le
#print axioms Found.Owf213.len_ok
#print axioms Found.Owf213.cand_goodP
