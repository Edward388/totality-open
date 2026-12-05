/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 288. found/Owf288 -- a pseudorandom generator with advice is strongly one-way, given
  the inversion distinguisher (T332L, PRG to OWF in the advice setting).

  DistLawA: for an inverter A with budget eA there is a distinguisher D with budget b and an advice map encR
  such that, on encA (encR n a) u with |u| = n + 1, D accepts when A on encA a u at fuel pe eA n returns y with G y = u, and accepts only strings u in the image of G.  Then a
  PRGa G (Owf9) is strongly one-way with advice (Owf27.StrongOWa): the count C of accepted G s is
  at least the inverter's success S, every accepted u of length n + 1 has a seed of length n (stretch,
  Owf2.image_count), so the count of accepted u is at most C, and the fooling bound with
  E + 2 = 2 (eA + 2) gives C (eA + 2) <= 2^n (as Owf3.prg_owf, now with advice and a separate
  budget for D).
    * DistLawA, prg_owf_a.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf287

namespace Found.Owf288

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (beqL count invOut)
open Found.Owf2 (count_le_one image_count)
open Found.Owf3 (acc outHit count_ext_len add_cancel_le half_le add_mul' beq_self and_true' e2)
open Found.Owf9 (PRGa cntGa cntUa)
open Found.Owf27 (StrongOWa)

def DistLawA (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool) : Prop :=
  forall (A : M.Prog) (eA : PE), Exists fun D : M.Prog => Exists fun b : PE =>
    Exists fun encR : Nat -> List Bool -> List Bool =>
    forall n a u, u.length = n + 1 ->
      (outHit G u (M.run A (pe eA n) (encA a u)) = true -> acc M D (pe b n) (encA (encR n a) u) = true) /\
      (acc M D (pe b n) (encA (encR n a) u) = true -> Exists fun y => G y = u)

theorem prg_owf_a (M : OM) (encA : List Bool -> List Bool -> List Bool) (G : List Bool -> List Bool)
    (hp : PRGa M encA G) (hl : DistLawA M encA G) : StrongOWa M encA G := by
  intro A eA
  have ⟨D, b, encR, hD⟩ := hl A eA
  have ⟨n0, hn⟩ := hp.fool D b (e2 eA)
  refine Exists.intro n0 (fun n hn0 adv => ?_)
  let C := cntGa M encA G D b n (encR n adv)
  have hS : count (fun x => invOut G x (M.run A (pe eA n) (encA adv (G x)))) (allBits n) <= C := by
    refine Found.Owf18.count_mono_len n _ _ (fun s hsl hs => ?_)
    show acc M D (pe b n) (encA (encR n adv) (G s)) = true
    have hs1 : (G s).length = n + 1 := by
      rw [hp.stretch s]
      exact congrArg Nat.succ hsl
    refine (hD n adv (G s) hs1).1 ?_
    have e : outHit G (G s) (M.run A (pe eA n) (encA adv (G s))) =
        invOut G s (M.run A (pe eA n) (encA adv (G s))) := by
      cases M.run A (pe eA n) (encA adv (G s)) with
      | none => rfl
      | some y => rfl
    exact e.trans hs
  have hU : cntUa M encA D b n (encR n adv) <= C := by
    have h1 : cntUa M encA D b n (encR n adv) =
        count (fun u => acc M D (pe b n) (encA (encR n adv) u) && Nat.beq u.length (n + 1)) (allBits (n + 1)) :=
      count_ext_len (n + 1) _ _ (fun x hx => by rw [hx, beq_self, and_true'])
    have h2 := image_count G (fun u => acc M D (pe b n) (encA (encR n adv) u) && Nat.beq u.length (n + 1)) n
      (allBits (n + 1)) (fun v => count_le_one (n + 1) v)
      (fun u hu => by
        have ha := Found.Owf2.and_left hu
        have hlen : u.length = n + 1 := Found.Pnp2.beq_eq _ _ (Found.Owf2.and_right hu)
        have ⟨y, hy⟩ := (hD n adv u hlen).2 ha
        refine Exists.intro y (And.intro ?_ hy)
        have hs := hp.stretch y
        rw [hy, hlen] at hs
        exact (Nat.succ.inj hs).symm)
    have h3 : count (fun s => acc M D (pe b n) (encA (encR n adv) (G s)) && Nat.beq (G s).length (n + 1)) (allBits n) =
        C :=
      count_ext_len n _ _ (fun x hx => by rw [hp.stretch x, hx, beq_self, and_true'])
    rw [h1]
    exact Nat.le_trans h2 (Nat.le_of_eq h3)
  have hb := hn n hn0 (encR n adv)
  have hb2 : (C + C) * (pe (e2 eA) n + 2) <= C * (pe (e2 eA) n + 2) + pow2 (n + 1) :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun m => m * (pe (e2 eA) n + 2))
      (show C * 2 = C + C from congrArg (fun m => m + C) (Nat.mul_one C)).symm))
      (Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul hU (Nat.le_refl _)) _))
  rw [add_mul'] at hb2
  have hc := add_cancel_le _ _ _ hb2
  have hx : C * (pe (e2 eA) n + 2) = C * (pe eA n + 2) + C * (pe eA n + 2) := by
    show C * ((pe eA n + 2) + (pe eA n + 2)) = _
    rw [Nat.left_distrib]
  rw [hx] at hc
  exact Nat.le_trans (Nat.mul_le_mul hS (Nat.le_refl _)) (half_le _ (pow2 n) hc)

end Found.Owf288

#print axioms Found.Owf288.prg_owf_a
