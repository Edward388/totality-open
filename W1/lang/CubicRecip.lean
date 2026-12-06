/-
  lang/CubicRecip — G2 (T43): cubic reciprocity at an inert prime q ≡ 2 (mod 3).

  p = 6n + 7, χ the cubic character of 𝔽_p (CubicChar), J = J(χ, χ) the primary prime of ℤ[ω] above p (JacobiNorm, JacobiPrimary),
  q = 3k + 2 prime, q ≠ p. In 𝔽_q[ω][C_p] (Cyclo3 over 𝔽_q, GroupRing), with φ the reduction ℤ[ω] → 𝔽_q[ω]:
    g^q = Σ χ(a)^q ζ^{qa} = Σ χ̄(a) ζ^{qa} = χ(q) ḡ                 (ω^q = ω², Frobenius additive, reindex a ↦ qa)
    g^{q+1} = χ(q) ḡ g = χ(q) X,   X = pζ⁰ − N
    g^{q+1} = (g³)^{k+1} = (J X)^{k+1} = J^{k+1} p^k X          (X² = pX)
  and the ζ¹ coefficient of X is −1, so
      cubic_recip_inert    χ_p(q) = J^{k+1} p^k  in 𝔽_q[ω]
  i.e. the cubic residue character of q modulo the primary prime J is read off from J modulo q (with p = J J̄,
  J^{k+1} p^k = J^{k+1}(J J̄)^k ≡ J^{(q²−1)/3}: Eisenstein's cubic reciprocity for a rational prime q ≡ 2 (mod 3)).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.JacobiPrimary

namespace CubicRecip

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm GroupRing GroupRingFrob
open LibRing (castZ castN)

variable (n k : Nat)

section Gen
variable {R : Type} (T : CRing R)

def ph (z : Int × Int) : R × R := (castZ T z.1, castZ T z.2)

theorem ph_add (x y : Int × Int) : ph T ((Cyclo3.cyc3 LibInt.intR).add x y) = (Cyclo3.cyc3 T).add (ph T x) (ph T y) := by
  apply Prod.ext
  · exact IntCast.castZ_add T x.1 y.1
  · exact IntCast.castZ_add T x.2 y.2

theorem ph_mul (x y : Int × Int) : ph T ((Cyclo3.cyc3 LibInt.intR).mul x y) = (Cyclo3.cyc3 T).mul (ph T x) (ph T y) := by
  apply Prod.ext
  · show castZ T (x.1 * y.1 + -(x.2 * y.2)) = T.add (T.mul (castZ T x.1) (castZ T y.1)) (T.neg (T.mul (castZ T x.2) (castZ T y.2)))
    rw [IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]
  · show castZ T (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = T.add (T.add (T.mul (castZ T x.1) (castZ T y.2)) (T.mul (castZ T x.2) (castZ T y.1))) (T.neg (T.mul (castZ T x.2) (castZ T y.2)))
    rw [IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]

theorem ph_neg (x : Int × Int) : ph T ((Cyclo3.cyc3 LibInt.intR).neg x) = (Cyclo3.cyc3 T).neg (ph T x) := by
  apply Prod.ext
  · exact HasseDavenport.castZ_neg T x.1
  · exact HasseDavenport.castZ_neg T x.2

theorem ph_one : ph T (Cyclo3.cyc3 LibInt.intR).one = (Cyclo3.cyc3 T).one := by
  apply Prod.ext
  · show castN T 1 = T.one
    exact add_zero' T _
  · rfl

theorem ph_zero : ph T (Cyclo3.cyc3 LibInt.intR).zero = (Cyclo3.cyc3 T).zero := rfl

theorem ph_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, ph T (sumK (Cyclo3.cyc3 LibInt.intR) f l) = sumK (Cyclo3.cyc3 T) (fun a => ph T (f a)) l
  | [] => rfl
  | a :: l => by
    show ph T ((Cyclo3.cyc3 LibInt.intR).add (f a) (sumK _ f l)) = (Cyclo3.cyc3 T).add (ph T (f a)) (sumK (Cyclo3.cyc3 T) (fun a => ph T (f a)) l)
    rw [ph_add, ph_sum f l]

theorem ph_delta {G : Type} [DecidableEq G] (x y : G) : ph T (delta (Cyclo3.cyc3 LibInt.intR) x y) = delta (Cyclo3.cyc3 T) x y := by
  unfold delta
  by_cases h : x = y
  · rw [ite_pos' _ _ h, ite_pos' _ _ h]; exact ph_one T
  · rw [ite_neg' _ _ h, ite_neg' _ _ h]; exact ph_zero T

/-- (S Y)^{m+1} = S^{m+1} P^m Y when Y² = P Y. -/
theorem pow_SY {S' : Type} (G : CRing S') (S P Y : S') (h : G.mul Y Y = G.mul P Y) : ∀ m,
    pw G (G.mul S Y) (m + 1) = G.mul (G.mul (pw G S (m + 1)) (pw G P m)) Y
  | 0 => by show G.mul G.one (G.mul S Y) = G.mul (G.mul (G.mul G.one S) G.one) Y; lib_ring
  | m + 1 => by
    show G.mul (pw G (G.mul S Y) (m + 1)) (G.mul S Y) = G.mul (G.mul (G.mul (pw G S (m + 1)) S) (G.mul (pw G P m) P)) Y
    rw [pow_SY G S P Y h m]
    rw [show G.mul (G.mul (G.mul (pw G S (m + 1)) (pw G P m)) Y) (G.mul S Y) = G.mul (G.mul (G.mul (pw G S (m + 1)) (pw G P m)) S) (G.mul Y Y) by lib_ring, h]
    lib_ring

theorem pw_mul_split {S' : Type} (G : CRing S') (x : S') (a b : Nat) : pw G x (a * b) = pw G (pw G x a) b := (TwoPower.pwpow G x a b).symm
end Gen

def mp (u : V (Int × Int) ((6 * n + 5 + 1) + 1)) : V (Zp (3 * k + 1) × Zp (3 * k + 1)) ((6 * n + 5 + 1) + 1) := tb (6 * n + 5 + 1) (fun a => ph (ring (3 * k + 1)) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u a))

theorem mp_mul (u v : V (Int × Int) ((6 * n + 5 + 1) + 1)) : gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k u) (mp n k v) = mp n k (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u v) :=
  ext (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) _ _ (fun c => by
    unfold mp
    rw [gt_tb, gt_mul, gt_mul, ph_sum]
    exact sumK_ext (Cyclo3.cyc3 (ring (3 * k + 1))) _ _ (fun a => by rw [gt_tb, gt_tb, ph_mul]) _)

theorem mp_mono (s : Int × Int) (a : Zp (6 * n + 5 + 1)) : mp n k (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) a s) = mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) a (ph (ring (3 * k + 1)) s) :=
  ext (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) _ _ (fun c => by unfold mp; rw [gt_tb, gt_mono, gt_mono, ph_mul, ph_delta])

theorem charq : nsm (Cyclo3.cyc3 (ring (3 * k + 1))) (3 * k + 1 + 1) (Cyclo3.cyc3 (ring (3 * k + 1))).one = (Cyclo3.cyc3 (ring (3 * k + 1))).zero := by
  have h := char_p (3 * k + 1)
  have hn : ∀ m, nsm (Cyclo3.cyc3 (ring (3 * k + 1))) m (Cyclo3.cyc3 (ring (3 * k + 1))).one = (nsm (ring (3 * k + 1)) m (ring (3 * k + 1)).one, nsm (ring (3 * k + 1)) m (ring (3 * k + 1)).zero) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => show (Cyclo3.cyc3 (ring (3 * k + 1))).add (nsm (Cyclo3.cyc3 (ring (3 * k + 1))) m (Cyclo3.cyc3 (ring (3 * k + 1))).one) (Cyclo3.cyc3 (ring (3 * k + 1))).one = _; rw [ih]; rfl
  rw [hn, h]
  apply Prod.ext
  · rfl
  · show nsm (ring (3 * k + 1)) (3 * k + 1 + 1) (ring (3 * k + 1)).zero = (ring (3 * k + 1)).zero
    rw [nsm_eq_mul, mul_zero]

theorem om_pow (z : Zp (3 * k + 1) × Zp (3 * k + 1)) (h3 : pw (Cyclo3.cyc3 (ring (3 * k + 1))) z 3 = (Cyclo3.cyc3 (ring (3 * k + 1))).one) : ∀ m, pw (Cyclo3.cyc3 (ring (3 * k + 1))) z (3 * m + 2) = (Cyclo3.cyc3 (ring (3 * k + 1))).mul z z
  | 0 => by show (Cyclo3.cyc3 (ring (3 * k + 1))).mul ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (Cyclo3.cyc3 (ring (3 * k + 1))).one z) z = _; rw [(Cyclo3.cyc3 (ring (3 * k + 1))).one_mul]
  | m + 1 => by
    rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by lib_nat, HasseCM.pw_add', om_pow z h3 m, h3]; lib_ring

theorem coefK (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (Q : Zp (6 * n + 5 + 1)) (hQ : Q ≠ (ring (6 * n + 5 + 1)).zero) (s : Zp (6 * n + 5 + 1) → Zp (3 * k + 1) × Zp (3 * k + 1)) (c : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 (ring (3 * k + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * k + 1))).mul (s a) (delta (Cyclo3.cyc3 (ring (3 * k + 1))) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1)) = s ((ring (6 * n + 5 + 1)).mul (iv n Q) c) := by
  have hQQ := iv_mul n hpr Q hQ
  have e := reindex (Cyclo3.cyc3 (ring (3 * k + 1))) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring (3 * k + 1)))) (fun a => (ring (6 * n + 5 + 1)).mul Q a) (fun b => (ring (6 * n + 5 + 1)).mul (iv n Q) b)
    (fun x => by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q x) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) x by lib_ring, hQQ]; lib_ring)
    (fun y => by rw [show (ring (6 * n + 5 + 1)).mul Q ((ring (6 * n + 5 + 1)).mul (iv n Q) y) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) y by lib_ring, hQQ]; lib_ring)
    (fun b => (Cyclo3.cyc3 (ring (3 * k + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * k + 1))) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b)))
  have e2 : sumK (Cyclo3.cyc3 (ring (3 * k + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * k + 1))).mul (s a) (delta (Cyclo3.cyc3 (ring (3 * k + 1))) c ((ring (6 * n + 5 + 1)).mul Q a))) (GroupRing.L (6 * n + 5 + 1))
      = sumK (Cyclo3.cyc3 (ring (3 * k + 1))) (fun a => (fun b => (Cyclo3.cyc3 (ring (3 * k + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * k + 1))) b c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) b))) ((ring (6 * n + 5 + 1)).mul Q a)) (GroupRing.L (6 * n + 5 + 1)) :=
    sumK_ext (Cyclo3.cyc3 (ring (3 * k + 1))) _ _ (fun a => by
      show _ = (Cyclo3.cyc3 (ring (3 * k + 1))).mul (delta (Cyclo3.cyc3 (ring (3 * k + 1))) ((ring (6 * n + 5 + 1)).mul Q a) c) (s ((ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a)))
      rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = a by rw [show (ring (6 * n + 5 + 1)).mul (iv n Q) ((ring (6 * n + 5 + 1)).mul Q a) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (iv n Q) Q) a by lib_ring, hQQ]; lib_ring,
        delta_symm, (Cyclo3.cyc3 (ring (3 * k + 1))).mul_comm]) _
  rw [e2]
  exact e.trans (pick (Cyclo3.cyc3 (ring (3 * k + 1))) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 (ring (3 * k + 1)))) _ c)

theorem ph_pow (z : Int × Int) : ∀ m, pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) z) m = ph (ring (3 * k + 1)) (pw (Cyclo3.cyc3 LibInt.intR) z m)
  | 0 => (ph_one (ring (3 * k + 1))).symm
  | m + 1 => by show (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) z) m) (ph (ring (3 * k + 1)) z) = ph (ring (3 * k + 1)) ((Cyclo3.cyc3 LibInt.intR).mul (pw (Cyclo3.cyc3 LibInt.intR) z m) z); rw [ph_pow z m, ph_mul]

theorem nsm_zero'' {S' : Type} (G' : CRing S') : ∀ m, nsm G' m G'.zero = G'.zero
  | 0 => rfl
  | m + 1 => by show G'.add (nsm G' m G'.zero) G'.zero = G'.zero; rw [nsm_zero'' G' m]; exact add_zero' G' _

theorem mono0_pow {S' : Type} (K' : CRing S') (m' : Nat) (s : S') (j : Nat) :
    pw (gring K' m') (mono K' m' (ring m').zero s) j = mono K' m' (ring m').zero (pw K' s j) := by
  rw [mono_pow, nsm_zero'']

theorem mono0_mul2 {S' : Type} (K' : CRing S') (m' : Nat) (s t : S') :
    gmul K' m' (mono K' m' (ring m').zero s) (mono K' m' (ring m').zero t) = mono K' m' (ring m').zero (K'.mul s t) := by
  rw [mono_mul, show (ring m').add (ring m').zero (ring m').zero = (ring m').zero by lib_ring]

/-- (φχ(x))^q = φχ̄(x). -/
theorem frob_val (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) : pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (chi3 n w x)) (3 * k + 1 + 1) = ph (ring (3 * k + 1)) (cb n w x) := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx]; unfold cb; rw [chi3_zero]
    show (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Cyclo3.cyc3 LibInt.intR).zero) (3 * k + 1)) (ph (ring (3 * k + 1)) (Cyclo3.cyc3 LibInt.intR).zero) = ph (ring (3 * k + 1)) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero)
    rw [ph_zero, mul_zero, zero_mul']; rfl
  · have h3 : pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (chi3 n w x)) 3 = (Cyclo3.cyc3 (ring (3 * k + 1))).one := by
      rw [ph_pow]
      match exists_i n hpr w hw1 hw3 x hx with
      | ⟨i, hi, ei⟩ =>
        rw [val_of n hpr w hw1 hw3 x hx i hi ei]
        match i, hi with
        | 0, _ => exact ph_one (ring (3 * k + 1))
        | 1, _ => exact ph_one (ring (3 * k + 1))
        | 2, _ => exact ph_one (ring (3 * k + 1))
        | j + 3, hj => exact absurd hj (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 j) h))
    rw [show 3 * k + 1 + 1 = 3 * k + 2 by lib_nat, om_pow k _ h3 k]
    unfold cb; rw [ph_mul]

theorem cb_iv (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) (hx : x ≠ (ring (6 * n + 5 + 1)).zero) : cb n w (iv n x) = chi3 n w x := by
  have hix : iv n x ≠ (ring (6 * n + 5 + 1)).zero := fun e => by
    have := iv_mul n hpr x hx
    rw [e, zero_mul'] at this
    exact one_ne_zero'' n this.symm
  rw [← chi_iv n hpr w hw1 hw3 (iv n x) hix, iv_iv n hpr]

/-- **Cubic reciprocity at an inert q = 3k + 2**: χ_p(q) = J^{k+1} p^k in 𝔽_q[ω]. -/
theorem cubic_recip_inert (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * k + 1 + 1) → d = 1 ∨ d = 3 * k + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (hQ : nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) :
    ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one)) = (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Pe n)) k) := by
  -- g^q = χ(q) ḡ
  have hfrob : pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w)) (3 * k + 1 + 1) = gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one)))) (mp n k (G1 n ((ring (6 * n + 5 + 1)).mul w w))) :=
    ext (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) _ _ (fun c => by
      have hd := decomp (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (G1 n w))
      refine (congrArg (fun u => gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) u (3 * k + 1 + 1)) c) hd).trans ?_
      show gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (sumK (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) _ (GroupRing.L (6 * n + 5 + 1))) (3 * k + 1 + 1)) c = _
      rw [frob_sum (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (3 * k) hq (charq k), gt_sum, mono0_mulg]
      have e2 : sumK (Cyclo3.cyc3 (ring (3 * k + 1))) (fun a => gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) a (gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (G1 n w)) a)) (3 * k + 1 + 1)) c) (GroupRing.L (6 * n + 5 + 1))
          = sumK (Cyclo3.cyc3 (ring (3 * k + 1))) (fun a => (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (chi3 n w a)) (3 * k + 1 + 1)) (delta (Cyclo3.cyc3 (ring (3 * k + 1))) c ((ring (6 * n + 5 + 1)).mul (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one) a))) (GroupRing.L (6 * n + 5 + 1)) :=
        sumK_ext (Cyclo3.cyc3 (ring (3 * k + 1))) _ _ (fun a => by
          rw [mono_pow, gt_mono, nsm_eq_mul]
          unfold mp G1; rw [gt_tb, gt_tb]) _
      rw [e2, coefK n k hpr _ hQ (fun a => pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (chi3 n w a)) (3 * k + 1 + 1)) c, frob_val n k hpr w hw1 hw3, cb_mul n hpr w hw1 hw3, cb_iv n hpr w hw1 hw3 _ hQ,
        ph_mul, (cb_eq n hpr w hw1 hw3 c).1]
      unfold mp G1; rw [gt_tb, gt_tb])
  -- g^{q+1} = χ(q) X
  have hY : gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (G1 n ((ring (6 * n + 5 + 1)).mul w w))) (mp n k (G1 n w)) = mp n k (Xv n) := by
    rw [mp_mul, gm_comm, gg n hpr w hw1 hw3]
  have L1 : pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w)) (3 * k + 1 + 1 + 1) = gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one)))) (mp n k (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w)) (3 * k + 1 + 1)) (mp n k (G1 n w)) = _
    rw [hfrob, gm_assoc, hY]
  -- g^{q+1} = (g³)^{k+1} = J^{k+1} p^k X
  have hg3 : pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w)) 3 = gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (J n w))) (mp n k (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (gone (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w))) (mp n k (G1 n w))) (mp n k (G1 n w)) = _
    rw [gm_one, mp_mul, mp_mul, sq1 n hpr w hw1 hw3,
      show gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) (G1 n w)
        = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) by
          rw [gm_assoc, gm_comm (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n ((ring (6 * n + 5 + 1)).mul w w))],
      gg n hpr w hw1 hw3, ← mp_mul, mp_mono]
  have hYY : (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)).mul (mp n k (Xv n)) (mp n k (Xv n)) = (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (Pe n))) (mp n k (Xv n)) := by
    show gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) _ _ = gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) _ _
    rw [mp_mul, XX, ← mp_mul, mp_mono]
  have L2 : pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mp n k (G1 n w)) (3 * k + 1 + 1 + 1) = gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Pe n)) k))) (mp n k (Xv n)) := by
    rw [show 3 * k + 1 + 1 + 1 = 3 * (k + 1) by lib_nat, pw_mul_split, hg3]
    rw [show gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (J n w))) (mp n k (Xv n)) = (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (J n w))) (mp n k (Xv n)) from rfl,
      pow_SY (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) _ _ _ hYY k]
    show gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (J n w))) (k + 1)) (pw (gring (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1)) (mono (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (ph (ring (3 * k + 1)) (Pe n))) k)) (mp n k (Xv n)) = _
    rw [mono0_pow, mono0_pow, mono0_mul2]
  have key := L1.symm.trans L2
  have k1 := congrArg (fun u => gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) u (ring (6 * n + 5 + 1)).one) key
  have k2 : (Cyclo3.cyc3 (ring (3 * k + 1))).mul (ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one))) (gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (Xv n)) (ring (6 * n + 5 + 1)).one)
      = (Cyclo3.cyc3 (ring (3 * k + 1))).mul ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Pe n)) k)) (gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (Xv n)) (ring (6 * n + 5 + 1)).one) := by
    have := k1
    rw [mono0_mulg, mono0_mulg] at this
    exact this
  have hX1 : gt (Cyclo3.cyc3 (ring (3 * k + 1))) (6 * n + 5 + 1) (mp n k (Xv n)) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 (ring (3 * k + 1))).neg (Cyclo3.cyc3 (ring (3 * k + 1))).one := by
    unfold mp; rw [gt_tb]
    have : gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (ring (6 * n + 5 + 1)).one = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
      unfold Xv gadd gneg Nv
      rw [gt_tb, gt_mono, gt_tb, gt_tb]
      unfold delta; rw [ite_neg' _ _ (one_ne_zero'' n)]
      lib_ring
    rw [this, ph_neg, ph_one]
  rw [hX1] at k2
  calc ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one))
      = (Cyclo3.cyc3 (ring (3 * k + 1))).mul ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one))) ((Cyclo3.cyc3 (ring (3 * k + 1))).neg (Cyclo3.cyc3 (ring (3 * k + 1))).one)) ((Cyclo3.cyc3 (ring (3 * k + 1))).neg (Cyclo3.cyc3 (ring (3 * k + 1))).one) := by lib_ring
    _ = (Cyclo3.cyc3 (ring (3 * k + 1))).mul ((Cyclo3.cyc3 (ring (3 * k + 1))).mul ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) (k + 1)) (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (Pe n)) k)) ((Cyclo3.cyc3 (ring (3 * k + 1))).neg (Cyclo3.cyc3 (ring (3 * k + 1))).one)) ((Cyclo3.cyc3 (ring (3 * k + 1))).neg (Cyclo3.cyc3 (ring (3 * k + 1))).one) := by rw [k2]
    _ = _ := by lib_ring

end CubicRecip

#print axioms CubicRecip.ph_add
#print axioms CubicRecip.ph_mul
#print axioms CubicRecip.ph_neg
#print axioms CubicRecip.ph_one
#print axioms CubicRecip.ph_zero
#print axioms CubicRecip.ph_sum
#print axioms CubicRecip.ph_delta
#print axioms CubicRecip.pow_SY
#print axioms CubicRecip.pw_mul_split
#print axioms CubicRecip.mp_mul
#print axioms CubicRecip.mp_mono
#print axioms CubicRecip.charq
#print axioms CubicRecip.om_pow
#print axioms CubicRecip.coefK
#print axioms CubicRecip.ph_pow
#print axioms CubicRecip.nsm_zero''
#print axioms CubicRecip.mono0_pow
#print axioms CubicRecip.mono0_mul2
#print axioms CubicRecip.frob_val
#print axioms CubicRecip.cb_iv
#print axioms CubicRecip.cubic_recip_inert
