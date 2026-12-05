/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 256. found/Owf256 -- the XOR of all stretched candidates fools at every large
  security parameter (T332L, P5d closed).

  For a computable strong one-way f and a distinguisher D with fuel pe b: at N = Nb n, candidate
  i <= K0 + 1 (K0 = bl (N+N) (t+1)) is the l-fold stretch of the padded candidate family at
  pAt i = pc N (t+1) (K0+1-i) i ((K0+1-i) C) K0, and the final generator is the XOR of all
  candidates on one concatenated seed (lengths lsAll).  Some index is Good (Owf214.good_ex); it
  fools the XOR adversary (Owf251.good_stretch), so the XOR fools D (Owf254.xor_fool):
      #{w : D(a, XOR)} 2^l F <= #{u : D(a, u)} 2^S F + 2^(S+l),   S = total seed length,
  under the side bounds of Owf251 for every candidate and l <= c(N).
    * bl_mul, sumN_mid, fool_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf255

namespace Found.Owf256

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf3 (acc)
open Found.Owf5 (pow2_add)
open Found.Owf9 (Gk)
open Found.Owf27 (StrongOWa)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf123 (lgC)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf211 (pG pL)
open Found.Owf212 (encN)
open Found.Owf214 (Nb)
open Found.Owf240 (xorAll)
open Found.Owf243 (padT)
open Found.Owf245 (pc GCf)
open Found.Owf252 (sumN outs)
open Found.Owf255 (m1Of m1Of_add slen lsFrom len_lsFrom lsFrom_split)

theorem bl_mul (K : Nat) : forall t, bl K t = t * K
  | 0 => (Nat.zero_mul K).symm
  | t + 1 => by
    show K + bl K t = (t + 1) * K
    rw [bl_mul K t]
    lib_nat

theorem sumN_mid (n : Nat) (y : List Nat) : forall x : List Nat, sumN (x ++ n :: y) = sumN x + (n + sumN y)
  | [] => (Nat.zero_add _).symm
  | a :: x => by
    show a + sumN (x ++ n :: y) = a + sumN x + (n + sumN y)
    rw [sumN_mid n y x]
    generalize sumN x = A
    generalize n + sumN y = B
    lib_nat

/-- K0 at (f, N, t). -/
def K0 (N t : Nat) : Nat := bl (N + N) (t + 1)

/-- The per-unit block length C at (f, N, t). -/
def Cc (f : List Bool -> List Bool) (N t : Nat) : Nat := (t + 1) * (LFG (kfG lgC) f N + (N + 1))

/-- The parameter string of candidate i. -/
def pAt (f : List Bool -> List Bool) (N t i : Nat) : List Bool :=
  pc N (t + 1) (m1Of (K0 N t) i) i (m1Of (K0 N t) i * Cc f N t) (K0 N t)

/-- Candidate i, stretched to l bits. -/
def Gall (f : List Bool -> List Bool) (N t l : Nat) (i : Nat) (s : List Bool) : List Bool :=
  Gk (padT (GCf (FG (kfG lgC) f)) (pAt f N t i)) l s

/-- The seed lengths of all candidates. -/
def lsAll (f : List Bool -> List Bool) (N t : Nat) : List Nat :=
  lsFrom (Cc f N t) (K0 N t) (K0 N t) 0 (K0 N t + 1 + 1)

/-- The final generator at (N, t, l): the XOR of all candidates. -/
def Gfin (f : List Bool -> List Bool) (N t l : Nat) (w : List Bool) : List Bool :=
  xorAll l (outs (Gall f N t l) 0 (lsAll f N t) w)

theorem fool_all (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n)
    (hw : StrongOWa RMN encN f) (L e c : PE) (D : RMN.Prog) (b : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t l F : Nat),
      t + 1 = pL (Nb n) * pG (Nb n) ->
      1 <= l -> l <= pe c (Nb n) ->
      10 * (l * F + 2) <= pow2 (Nb n) ->
      2 * (l * F + 2) * (t + 1) <= pe e (Nb n) + 2 ->
      (forall i, i <= K0 (Nb n) t + 1 -> (pAt f (Nb n) t i).length + l <= pe L (Nb n)) ->
      (forall i, i <= K0 (Nb n) t + 1 -> slen (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) i + 1 <= pe L (Nb n)) ->
      count (fun w => acc RMN D (pe b (Nb n)) (encN a (Gfin f (Nb n) t l w))) (allBits (sumN (lsAll f (Nb n) t))) *
          pow2 l * F <=
        count (fun u => acc RMN D (pe b (Nb n)) (encN a u)) (allBits l) * pow2 (sumN (lsAll f (Nb n) t)) * F +
          pow2 (sumN (lsAll f (Nb n) t) + l) := by
  have ⟨D'', b'', hx⟩ := Found.Owf254.xor_fool c D b
  have ⟨n0, h0⟩ := Found.Owf251.good_stretch f hf Lf hlf cf hLf hw L e D'' b''
  refine Exists.intro n0 (fun n hn a t l F ht hl hlc hK hE hP hS => ?_)
  have ⟨m2, hm2le, hg⟩ := Found.Owf214.good_ex f (Nb n)
  have hmK : m2 <= K0 (Nb n) t + 1 := by
    have e1 : pL (Nb n) * pG (Nb n) * (Nb n + Nb n) = K0 (Nb n) t := by
      rw [<- ht]
      exact (bl_mul (Nb n + Nb n) (t + 1)).symm
    rw [e1] at hm2le
    exact Nat.le_trans hm2le (Nat.le_succ _)
  have hm := m1Of_add (K0 (Nb n) t) m2 hmK
  have eK : K0 (Nb n) t + 1 + 1 = m2 + (m1Of (K0 (Nb n) t) m2 + 1) := by
    rw [<- hm]
    generalize m1Of (K0 (Nb n) t) m2 = x
    lib_nat
  have eL : lsAll f (Nb n) t =
      lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) 0 m2 ++
        slen (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) m2 ::
          lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) (m2 + 1) (m1Of (K0 (Nb n) t) m2) := by
    show lsFrom _ _ _ 0 (K0 (Nb n) t + 1 + 1) = _
    rw [eK, lsFrom_split, Nat.zero_add]
  have h1 := hx (Nb n) (Gall f (Nb n) t l) l F hlc (fun i s => Found.Owf11.Gk_len _ l s)
    (lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) 0 m2)
    (lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) (m2 + 1) (m1Of (K0 (Nb n) t) m2))
    (slen (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) m2)
    (by rw [len_lsFrom]; exact fun a' => h0 n hn a' t (m1Of (K0 (Nb n) t) m2) m2 l F ht hg hm hl hK hE (hP m2 hmK) (hS m2 hmK)) a
  show count (fun w => acc RMN D (pe b (Nb n)) (encN a (xorAll l (outs (Gall f (Nb n) t l) 0 (lsAll f (Nb n) t) w))))
      (allBits (sumN (lsAll f (Nb n) t))) * pow2 l * F <= _
  rw [eL, sumN_mid]
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  generalize sumN (lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) 0 m2) = s1
  generalize sumN (lsFrom (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) (m2 + 1) (m1Of (K0 (Nb n) t) m2)) = s2
  generalize slen (Cc f (Nb n) t) (K0 (Nb n) t) (K0 (Nb n) t) m2 = n1
  generalize count (fun u => acc RMN D (pe b (Nb n)) (encN a u)) (allBits l) = X
  rw [pow2_add (s1 + (n1 + s2)) l, pow2_add s1 (n1 + s2), pow2_add n1 s2, pow2_add s1 s2, pow2_add n1 l]
  generalize pow2 s1 = A
  generalize pow2 s2 = B
  generalize pow2 n1 = P
  generalize pow2 l = Q
  lib_nat

end Found.Owf256

#print axioms Found.Owf256.bl_mul
#print axioms Found.Owf256.sumN_mid
#print axioms Found.Owf256.fool_all
