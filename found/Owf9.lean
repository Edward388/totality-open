/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 9. found/Owf9 -- generators secure against programs with advice, the iterated
  generator, and one step of the hybrid argument (Blum--Micali / Yao stretch, counting form).

  Over the machine model with output (Pnp3.OM), a distinguisher D reads encA a u (advice a,
  string u). With counts over all strings:
    * PRGa M encA G: G stretches by one bit and for every D, budget b and polynomial e there is
      n0 such that for all n >= n0 and every advice a the advantage of D (a, .) is at most
      1 / (e(n) + 2) (non-uniform security: n0 does not depend on a);
    * Gk G j s: the first j bits of the iterated generator, Gk (j + 1) s = head (G s) ::
      Gk j (tail (G s));
    * hyb D a i j: the acceptances of D (a, r ++ Gk j s) summed over r of length i and seeds s of
      length n (hybrid with i true random bits);
    * HybLaw: for every D there is D' with D'(encR r a, u) = D(a, r ++ head u :: Gk j (tail u))
      (a law of the model: the advice holds r, the program computes Gk j);
    * sum_snoc: summing over strings of length i + 1 is summing f (r ++ [false]) + f (r ++ [true])
      over strings r of length i;
    * pair: for all large n, every advice a, every i and j,
        hyb D a i (j + 1) * 2 * (e + 2) <= hyb D a (i + 1) j * (e + 2) + 2^i * 2^(n + 1),
      by the security of G against D' with advice (r, a), summed over r.
  Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.Owf8

namespace Found.Owf9

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (mapC allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count count_app count_mapC)
open Found.Owf3 (acc add_mul')
open Found.Owf8 (sumL sumL_app sumL_mapC sumL_le_const len_allBits)

def hd : List Bool -> Bool
  | [] => false
  | b :: _ => b

def tl : List Bool -> List Bool
  | [] => []
  | _ :: s => s

def Gk (G : List Bool -> List Bool) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | j + 1, s => hd (G s) :: Gk G j (tl (G s))

section
variable (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)

def cntGa (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) : Nat :=
  count (fun s => acc M D (pe b n) (encA a (G s))) (allBits n)

def cntUa (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) : Nat :=
  count (fun u => acc M D (pe b n) (encA a u)) (allBits (n + 1))

structure PRGa : Prop where
  easy : Exists fun pf : M.Prog => Exists fun e : PE => forall x, M.run pf (pe e x.length) x = some (G x)
  stretch : forall s, (G s).length = s.length + 1
  fool : forall (D : M.Prog) (b e : PE), Exists fun n0 => forall n, n0 <= n -> forall a,
    (cntGa M encA G D b n a * 2) * (pe e n + 2) <= cntUa M encA D b n a * (pe e n + 2) + pow2 (n + 1)

def hyb (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (i j : Nat) : Nat :=
  sumL (fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G j s))) (allBits n)) (allBits i)

def HybLaw (encR : List Bool -> List Bool -> List Bool) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun D' : M.Prog => Exists fun b' : PE =>
    forall n j r a u, acc M D' (pe b' n) (encA (encR r a) u) =
      acc M D (pe b n) (encA a (r ++ hd u :: Gk G j (tl u)))

end

theorem app_snoc (b : Bool) (t : List Bool) : forall r : List Bool, (r ++ [b]) ++ t = r ++ b :: t
  | [] => rfl
  | x :: r => congrArg (x :: ·) (app_snoc b t r)

theorem sum_snoc (f : List Bool -> Nat) : forall i,
    sumL f (allBits (i + 1)) = sumL (fun r => f (r ++ [false]) + f (r ++ [true])) (allBits i) := by
  intro i
  induction i generalizing f with
  | zero =>
    show (0 + f [true]) + f [false] = 0 + (f [false] + f [true])
    rw [Nat.zero_add, Nat.zero_add, Nat.add_comm]
  | succ i ih =>
    show sumL f (mapC false (allBits (i + 1)) ++ mapC true (allBits (i + 1))) =
      sumL (fun r => f (r ++ [false]) + f (r ++ [true])) (mapC false (allBits i) ++ mapC true (allBits i))
    rw [sumL_app, sumL_app, sumL_mapC, sumL_mapC, sumL_mapC, sumL_mapC,
      ih (fun x => f (false :: x)), ih (fun x => f (true :: x))]
    rfl

theorem sumL_mono (f g : List Bool -> Nat) : forall A : List (List Bool),
    (forall r, InL r A -> f r <= g r) -> sumL f A <= sumL g A
  | [], _ => Nat.le_refl 0
  | x :: A, h => Nat.add_le_add (sumL_mono f g A (fun r hr => h r (Or.inr hr))) (h x (Or.inl rfl))

theorem sumL_mulR (f : List Bool -> Nat) (c : Nat) : forall A : List (List Bool),
    sumL (fun r => f r * c) A = sumL f A * c
  | [] => (Nat.zero_mul c).symm
  | x :: A => by
    show sumL (fun r => f r * c) A + f x * c = (sumL f A + f x) * c
    rw [sumL_mulR f c A, add_mul']

theorem sumL_add (f g : List Bool -> Nat) : forall A : List (List Bool),
    sumL (fun r => f r + g r) A = sumL f A + sumL g A
  | [] => rfl
  | x :: A => by
    show sumL (fun r => f r + g r) A + (f x + g x) = sumL f A + f x + (sumL g A + g x)
    rw [sumL_add f g A, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (f x) (sumL g A) (g x)]

theorem sumL_const (c : Nat) (A : List (List Bool)) : sumL (fun _ => c) A <= count (fun _ => true) A * c :=
  sumL_le_const (fun _ => c) c A (fun _ _ => Nat.le_refl c)

/-- One step of the hybrid argument, summed over the random prefixes. -/
theorem pair (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (encR : List Bool -> List Bool -> List Bool) (hp : PRGa M encA G) (hl : HybLaw M encA G encR)
    (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall a i j,
      hyb M encA G D b n a i (j + 1) * 2 * (pe e n + 2) <=
        hyb M encA G D b n a (i + 1) j * (pe e n + 2) + pow2 i * pow2 (n + 1) := by
  cases hl D b with
  | intro D' h' =>
    cases h' with
    | intro b' hD' =>
      cases hp.fool D' b' e with
      | intro n0 hn =>
        refine Exists.intro n0 (fun n hn0 a i j => ?_)
        let E := pe e n + 2
        let cG : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G (j + 1) s))) (allBits n)
        let cU : List Bool -> Nat := fun r => count (fun s => acc M D (pe b n) (encA a (r ++ Gk G j s))) (allBits n)
        have hr : forall r, cG r * 2 * E <= (cU (r ++ [false]) + cU (r ++ [true])) * E + pow2 (n + 1) := by
          intro r
          have t := hn n hn0 (encR r a)
          have e1 : cntGa M encA G D' b' n (encR r a) = cG r := by
            show count _ (allBits n) = count _ (allBits n)
            refine Found.Owf3.count_ext _ _ (fun s => ?_) (allBits n)
            rw [hD' n j r a (G s)]
            rfl
          have e2 : cntUa M encA D' b' n (encR r a) = cU (r ++ [false]) + cU (r ++ [true]) := by
            show count _ (mapC false (allBits n) ++ mapC true (allBits n)) = _
            rw [count_app, count_mapC, count_mapC]
            show count _ (allBits n) + count _ (allBits n) = count _ (allBits n) + count _ (allBits n)
            refine addEq (Found.Owf3.count_ext _ _ (fun s => ?_) (allBits n))
              (Found.Owf3.count_ext _ _ (fun s => ?_) (allBits n))
            · rw [hD' n j r a (false :: s), app_snoc]
              rfl
            · rw [hD' n j r a (true :: s), app_snoc]
              rfl
          rw [e1, e2] at t
          exact t
        have hs := sumL_mono (fun r => cG r * 2 * E) (fun r => (cU (r ++ [false]) + cU (r ++ [true])) * E + pow2 (n + 1))
          (allBits i) (fun r _ => hr r)
        rw [sumL_add, sumL_mulR, sumL_mulR, sumL_mulR, ← sum_snoc cU i] at hs
        refine Nat.le_trans hs (Nat.add_le_add_left ?_ _)
        have t := sumL_const (pow2 (n + 1)) (allBits i)
        rw [len_allBits] at t
        exact t
where
  addEq {a b c d : Nat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by rw [h1, h2]

end Found.Owf9

#print axioms Found.Owf9.app_snoc
#print axioms Found.Owf9.sum_snoc
#print axioms Found.Owf9.sumL_mono
#print axioms Found.Owf9.sumL_mulR
#print axioms Found.Owf9.sumL_add
#print axioms Found.Owf9.sumL_const
#print axioms Found.Owf9.pair
#print axioms Found.Owf9.pair.addEq
