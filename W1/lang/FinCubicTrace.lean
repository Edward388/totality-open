/-
  lang/FinCubicTrace — T43, cycle 82: y² = x³ + 1 over any finite field 𝔽_q with q ≡ 1 (mod 3).

  Ports of CubicClass, CubicTrace and CubicSign to the interface:
    nq, chi_split, delta_cube_neg, psi_one_even     ψ(1) = 2((h − 1) − Σ nq)  (q = 2h + 1)
    cb, pw_split_ff, group3_ff                      sums over the cubic classes of 𝔽_q^×
    cube_sum_ff, psi_one_mod3_ff                    ψ(1) ≡ 1 (mod 3)
  (the trace theorem itself is assembled in the next file).

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.FinCubic
import W1.lang.CubicSign

namespace FinCubicTrace

open FTAChain YMChain FiniteRecChain FinField FinConic FinMoment FinCubic FinDLog OrdMul

variable {R : Type} [DecidableEq R] (F : FF R)

def nq (z : R) : Int := if chi F z = -1 then 1 else 0

theorem chi_split (z : R) : chi F z = 1 + -1 * delta Z z F.K.zero + -2 * nq F z := by
  by_cases hz : z = F.K.zero
  · rw [hz, chi_zero, FinMoment.delta_one _ _ rfl]
    unfold nq
    rw [chi_zero, ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl
  · rw [FinMoment.delta_zero _ _ hz]
    unfold nq
    cases FinClass.chi_cases F z with
    | inl h0 => exact absurd h0 (FinClass.chi_ne_zero F z hz)
    | inr h =>
      cases h with
      | inl h1 => rw [h1, ite_neg' _ _ (fun e => Int.noConfusion e)]; rfl
      | inr h1 => rw [h1, ite_pos' _ _ rfl]; rfl

theorem delta_cube_neg (z : R) :
    delta Z (F.K.add (cube F z) F.K.one) F.K.zero = delta Z (cube F (F.K.neg z)) F.K.one := by
  have ec : cube F (F.K.neg z) = F.K.neg (cube F z) := by unfold cube; lib_ring
  rw [ec]
  by_cases h : F.K.add (cube F z) F.K.one = F.K.zero
  · have h' : F.K.neg (cube F z) = F.K.one := by
      have := DetChain.neg_unique F.K _ _ h
      rw [this, DetChain.neg_neg']
    rw [FinMoment.delta_one _ _ h, FinMoment.delta_one _ _ h']
  · have h' : F.K.neg (cube F z) ≠ F.K.one := fun e => h (by rw [← e]; exact F.K.add_neg _)
    rw [FinMoment.delta_zero _ _ h, FinMoment.delta_zero _ _ h']

theorem psi_one_even (w : R) (hw1 : w ≠ F.K.one) (hw3 : cube F w = F.K.one) :
    psi F F.K.one = 2 * (Int.ofNat F.h + -1 + -1 * sumK Z (fun x => nq F (F.K.add (cube F x) F.K.one)) F.els) := by
  show sumK Z (fun x => chi F (F.K.add (cube F x) F.K.one)) F.els = _
  have pt : ∀ x, chi F (F.K.add (cube F x) F.K.one) = Z.add (Z.add 1 (Z.mul (-1) (delta Z (cube F (F.K.neg x)) F.K.one)))
      (Z.mul (-2) (nq F (F.K.add (cube F x) F.K.one))) := fun x => by
    rw [chi_split F, delta_cube_neg F]; rfl
  rw [sumK_ext Z _ _ pt, sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, FinMoment.sum_one F]
  have hneg : sumK Z (fun x => delta Z (cube F (F.K.neg x)) F.K.one) F.els = 3 := by
    have hr := reindex Z F.els F.comp F.K.neg F.K.neg (fun x => DetChain.neg_neg' F.K x)
      (fun x => DetChain.neg_neg' F.K x) (fun y => delta Z (cube F y) F.K.one)
    rw [hr]
    exact count_roots F w hw1 hw3
  rw [hneg]
  show Int.ofNat (2 * F.h + 1) + -1 * 3 + -2 * _ = _
  show 2 * Int.ofNat F.h + 1 + -1 * 3 + -2 * _ = _
  lib_int

def cb (t : R) : R := F.K.mul t (F.K.mul t t)

theorem pw_split_ff (g : R) (N i : Nat) :
    Frobenius.pw F.K g (3 * N + i) = F.K.mul (Frobenius.pw F.K g i) (cb F (Frobenius.pw F.K g N)) := by
  rw [show 3 * N + i = i + N * 3 by lib_nat, HasseCM.pw_add', ← TwoPower.pwpow]
  show F.K.mul (Frobenius.pw F.K g i) (F.K.mul (F.K.mul (F.K.mul F.K.one (Frobenius.pw F.K g N)) (Frobenius.pw F.K g N))
    (Frobenius.pw F.K g N)) = _
  unfold cb; lib_ring

theorem group3_ff (g : R) (hg0 : g ≠ F.K.zero) (G : R → Int) (hG : ∀ a t, t ≠ F.K.zero → G (F.K.mul a (cb F t)) = G a) :
    ∀ N, sumK LibInt.intR G (pows F g (3 * N)) = Int.ofNat N * (G F.K.one + G g + G (F.K.mul g g))
  | 0 => by show (0 : Int) = 0 * _; lib_int
  | N + 1 => by
    show G (Frobenius.pw F.K g (3 * N + 2)) + (G (Frobenius.pw F.K g (3 * N + 1)) + (G (Frobenius.pw F.K g (3 * N + 0))
      + sumK LibInt.intR G (pows F g (3 * N)))) = _
    have hgN := pw_ne_zero F g hg0 N
    rw [pw_split_ff F g N 2, pw_split_ff F g N 1, pw_split_ff F g N 0, hG _ _ hgN, hG _ _ hgN, hG _ _ hgN, group3_ff g hg0 G hG N]
    have e2 : Frobenius.pw F.K g 2 = F.K.mul g g := by show F.K.mul (F.K.mul F.K.one g) g = _; rw [F.K.one_mul]
    have e1 : Frobenius.pw F.K g 1 = g := F.K.one_mul g
    rw [e2, e1]
    show G (F.K.mul g g) + (G g + (G F.K.one + Int.ofNat N * (G F.K.one + G g + G (F.K.mul g g))))
      = (Int.ofNat N + 1) * (G F.K.one + G g + G (F.K.mul g g))
    lib_int

theorem sumR_pows_ff (g : R) (G : R → Int) : ∀ n,
    sumK LibInt.intR G (pows F g n) = CubicSign.sumR (fun k => G (Frobenius.pw F.K g k)) n
  | 0 => rfl
  | n + 1 => by
    show G (Frobenius.pw F.K g n) + sumK LibInt.intR G (pows F g n) = _
    rw [sumR_pows_ff g G n]; rfl

theorem cube_sum_ff (g : R) (hg : Ord F.K g (2 * F.h)) (N : Nat) (hN : 2 * F.h = 3 * N) (G : R → Int) :
    sumK LibInt.intR (fun x => G (cb F x)) F.els
      = G F.K.zero + 3 * CubicSign.sumR (fun k => G (cb F (Frobenius.pw F.K g k))) N := by
  rw [sum_split_ff F LibInt.intR g hg _ F.comp, sumR_pows_ff, congrArg (CubicSign.sumR _) hN, CubicSign.sumR_triple]
  · have : cb F F.K.zero = F.K.zero := by unfold cb; rw [DetChain.zero_mul']
    rw [this]; rfl
  · intro k
    show G (cb F (Frobenius.pw F.K g (k + N))) = G (cb F (Frobenius.pw F.K g k))
    have : cb F (Frobenius.pw F.K g (k + N)) = cb F (Frobenius.pw F.K g k) := by
      unfold cb
      rw [HasseCM.pw_add']
      have h3 : F.K.mul (Frobenius.pw F.K g N) (F.K.mul (Frobenius.pw F.K g N) (Frobenius.pw F.K g N)) = F.K.one := by
        have this : Frobenius.pw F.K g (3 * N) = F.K.one := (congrArg (Frobenius.pw F.K g) hN).symm.trans hg.1
        rw [show 3 * N = N * 3 by lib_nat, ← TwoPower.pwpow] at this
        rw [← this]
        show _ = F.K.mul (F.K.mul (F.K.mul F.K.one (Frobenius.pw F.K g N)) (Frobenius.pw F.K g N)) (Frobenius.pw F.K g N)
        lib_ring
      have e : F.K.mul (F.K.mul (Frobenius.pw F.K g k) (Frobenius.pw F.K g N))
          (F.K.mul (F.K.mul (Frobenius.pw F.K g k) (Frobenius.pw F.K g N)) (F.K.mul (Frobenius.pw F.K g k) (Frobenius.pw F.K g N)))
          = F.K.mul (F.K.mul (Frobenius.pw F.K g k) (F.K.mul (Frobenius.pw F.K g k) (Frobenius.pw F.K g k)))
            (F.K.mul (Frobenius.pw F.K g N) (F.K.mul (Frobenius.pw F.K g N) (Frobenius.pw F.K g N))) := by lib_ring
      rw [e, h3, F.K.mul_comm, F.K.one_mul]
    rw [this]

theorem psi_one_mod3_ff (N : Nat) (hN : 2 * F.h = 3 * N) : ∃ T : Int, psi F F.K.one = 1 + 3 * T := by
  match FinCyclic.primitive_root_ff F with
  | ⟨g, hg⟩ =>
    refine ⟨CubicSign.sumR (fun k => chi F (F.K.add (cb F (Frobenius.pw F.K g k)) F.K.one)) N, ?_⟩
    have h := cube_sum_ff F g hg N hN (fun y => chi F (F.K.add y F.K.one))
    show sumK Z (fun x => chi F (F.K.add (cube F x) F.K.one)) F.els = _
    rw [show (fun x => chi F (F.K.add (cube F x) F.K.one)) = (fun x => chi F (F.K.add (cb F x) F.K.one)) from rfl, h,
      F.K.zero_add, FinConic.chi_one F]

end FinCubicTrace

#print axioms FinCubicTrace.chi_split
#print axioms FinCubicTrace.delta_cube_neg
#print axioms FinCubicTrace.psi_one_even
#print axioms FinCubicTrace.pw_split_ff
#print axioms FinCubicTrace.group3_ff
#print axioms FinCubicTrace.sumR_pows_ff
#print axioms FinCubicTrace.cube_sum_ff
#print axioms FinCubicTrace.psi_one_mod3_ff
