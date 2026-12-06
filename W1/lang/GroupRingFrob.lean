/-
  lang/GroupRingFrob — G1 (T43): monomials and Frobenius in the group ring K[C_p] (lang/GroupRing).
    gt_nsm, gt_sum        coefficients of n·x and of a finite sum
    char_G                q·1 = 0 in K ⇒ q·1 = 0 in K[C_p]
    frob_sum              (Σ_a x_a)^q = Σ_a x_a^q in K[C_p] when K has characteristic q (Frobenius.frob_add)
    mono, gt_mono         s ζ^a
    mono_mul, mono_pow    (s ζ^a)(t ζ^b) = st ζ^(a+b),  (s ζ^a)^k = s^k ζ^(k a)
    decomp                every u is Σ_a u(a) ζ^a
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.GroupRing

namespace GroupRingFrob

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius

variable {R : Type} (K : CRing R) (m : Nat)

theorem gt_nsm (x : V R (m + 1)) (c : Zp m) : ∀ k, gt K m (nsm (gring K m) k x) c = nsm K k (gt K m x c)
  | 0 => gt_tb K m (fun _ => K.zero) c
  | k + 1 => by
    show gt K m (gadd K m (nsm (gring K m) k x) x) c = K.add (nsm K k (gt K m x c)) (gt K m x c)
    unfold gadd; rw [gt_tb, gt_nsm x c k]

theorem gt_sum {A : Type} (h : A → V R (m + 1)) (c : Zp m) : ∀ l : List A,
    gt K m (sumK (gring K m) h l) c = sumK K (fun a => gt K m (h a) c) l
  | [] => gt_tb K m (fun _ => K.zero) c
  | a :: l => by
    show gt K m (gadd K m (h a) (sumK (gring K m) h l)) c = K.add (gt K m (h a) c) (sumK K (fun a => gt K m (h a) c) l)
    unfold gadd; rw [gt_tb, gt_sum h c l]

theorem char_G (q : Nat) (hq : nsm K q K.one = K.zero) : nsm (gring K m) q (gring K m).one = (gring K m).zero :=
  ext K m _ _ (fun c => by
    rw [gt_nsm, nsm_eq_mul, hq, zero_mul']
    exact (gt_tb K m (fun _ => K.zero) c).symm)

theorem pw_zero_succ' {S : Type} (Kr : CRing S) (k : Nat) : pw Kr Kr.zero (k + 1) = Kr.zero := mul_zero Kr _

theorem frob_sum (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) {A : Type} (f : A → V R (m + 1)) : ∀ l : List A,
    pw (gring K m) (sumK (gring K m) f l) (j + 1 + 1) = sumK (gring K m) (fun a => pw (gring K m) (f a) (j + 1 + 1)) l
  | [] => pw_zero_succ' (gring K m) (j + 1)
  | a :: l => by
    show pw (gring K m) ((gring K m).add (f a) (sumK (gring K m) f l)) (j + 1 + 1) = (gring K m).add _ _
    rw [frob_add (gring K m) j hpr (char_G K m _ hp), frob_sum j hpr hp f l]

def mono (a : Zp m) (s : R) : V R (m + 1) := tb m (fun c => K.mul s (delta K c a))

theorem gt_mono (a : Zp m) (s : R) (c : Zp m) : gt K m (mono K m a s) c = K.mul s (delta K c a) := gt_tb K m _ c

theorem delta_shift (a b c : Zp m) : delta K ((ring m).add c ((ring m).neg a)) b = delta K c ((ring m).add a b) := by
  unfold delta
  by_cases h : c = (ring m).add a b
  · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [h]; lib_ring)]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [← e]; lib_ring))]

theorem mono_mul (a b : Zp m) (s t : R) : gmul K m (mono K m a s) (mono K m b t) = mono K m ((ring m).add a b) (K.mul s t) :=
  ext K m _ _ (fun c => by
    rw [gt_mul, gt_mono]
    have e : sumK K (fun x => K.mul (gt K m (mono K m a s) x) (gt K m (mono K m b t) ((ring m).add c ((ring m).neg x)))) (L m)
        = sumK K (fun x => K.mul (delta K x a) ((fun y => K.mul (K.mul s t) (delta K ((ring m).add c ((ring m).neg y)) b)) x)) (L m) :=
      sumK_ext K _ _ (fun x => by
        rw [gt_mono, gt_mono]
        show K.mul (K.mul s (delta K x a)) (K.mul t (delta K ((ring m).add c ((ring m).neg x)) b)) = K.mul (delta K x a) (K.mul (K.mul s t) (delta K ((ring m).add c ((ring m).neg x)) b))
        lib_ring) _
    rw [e]
    refine (pick K _ (CMInert.complete_allZ m K) _ a).trans ?_
    show K.mul (K.mul s t) (delta K ((ring m).add c ((ring m).neg a)) b) = _
    rw [delta_shift])

theorem mono_pow (a : Zp m) (s : R) : ∀ k, pw (gring K m) (mono K m a s) k = mono K m (nsm (ring m) k a) (pw K s k)
  | 0 => ext K m _ _ (fun c => by
      show gt K m (gone K m) c = _
      unfold gone; rw [gt_tb, gt_mono]
      show _ = K.mul K.one (delta K c (ring m).zero)
      rw [K.one_mul])
  | k + 1 => by
    show gmul K m (pw (gring K m) (mono K m a s) k) (mono K m a s) = mono K m ((ring m).add (nsm (ring m) k a) a) (K.mul (pw K s k) s)
    rw [mono_pow a s k, mono_mul]

theorem decomp (u : V R (m + 1)) : u = sumK (gring K m) (fun a => mono K m a (gt K m u a)) (L m) :=
  ext K m _ _ (fun c => by
    rw [gt_sum]
    have e : sumK K (fun a => gt K m (mono K m a (gt K m u a)) c) (L m) = sumK K (fun a => K.mul (delta K a c) (gt K m u a)) (L m) :=
      sumK_ext K _ _ (fun a => by rw [gt_mono, delta_symm, K.mul_comm]) _
    rw [e]
    exact (pick K _ (CMInert.complete_allZ m K) _ c).symm)

end GroupRingFrob

#print axioms GroupRingFrob.gt_nsm
#print axioms GroupRingFrob.gt_sum
#print axioms GroupRingFrob.char_G
#print axioms GroupRingFrob.pw_zero_succ'
#print axioms GroupRingFrob.frob_sum
#print axioms GroupRingFrob.gt_mono
#print axioms GroupRingFrob.delta_shift
#print axioms GroupRingFrob.mono_mul
#print axioms GroupRingFrob.mono_pow
#print axioms GroupRingFrob.decomp
