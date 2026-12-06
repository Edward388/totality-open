/-
  lang/ChebRoot — T43, cycle 403: a root of f_d in 𝔽_q, for every d and every prime ℓ = 2d + 1 at once.

  q = 2m + 3 prime, ℓ = j + 2 = 2d + 1 prime, f_d(x) = 0 in 𝔽_q  ⟹  ℓ | q − 1, ℓ | q + 1, or ℓ·1 = 0 in 𝔽_q.
    root_sq     D = x² − 4 a square s² (including D = 0, s = 0): z = (x + s)/2 ∈ 𝔽_q, zw = 1, z^d f_d(z + w) = Φ_ℓ(z), Fermat
    C_hom, fd_hom, geo_one_hom, e_add, e_neg    x ↦ (x, 0) commutes with C_k, f_d, geo 1 in 𝔽_q[√D]
    root_nsq    D a non-square: z = (x + √D)/2 ∈ 𝔽_q[√D], z^(q+1) = N(z) = 1
    root        both cases (Euler's criterion)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.ChebKey
import W1.lang.EulerHard
import W1.lang.Euler
import W1.lang.G4Map
import W1.lang.Fq2

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

theorem root_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) x d = (ring (2 * m + 1 + 1)).zero)
    (s : Zp (2 * m + 1 + 1)) (hs : (ring (2 * m + 1 + 1)).mul s s = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) :
    Dv (j + 1 + 1) (2 * m + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  obtain ⟨u, hu⟩ : ∃ u : Zp (2 * m + 1 + 1), u = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x s) i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Zp (2 * m + 1 + 1), v = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg s)) i := ⟨_, rfl⟩
  have huv : (ring (2 * m + 1 + 1)).mul u v = (ring (2 * m + 1 + 1)).one := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul s s)))) (ring (2 * m + 1 + 1)).zero := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by rw [hs]; lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
  have hsum : (ring (2 * m + 1 + 1)).add u v = x := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  have hp := phi_fd (ring (2 * m + 1 + 1)) u v huv d
  rw [hsum, hf, ← hjd] at hp
  have hg : geo (ring (2 * m + 1 + 1)) u (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by rw [← hp]; lib_ring
  have hu0 : u ≠ (ring (2 * m + 1 + 1)).zero := fun e => one_ne m (by rw [← huv, e]; lib_ring)
  have hferm : Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (ring (2 * m + 1 + 1)).mul u ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u) ((ring (2 * m + 1 + 1)).neg u) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  exact key (ring (2 * m + 1 + 1)) j hl u hg _ hferm

variable (n : Zp (2 * m + 1 + 1))

theorem e_add (a b : Zp (2 * m + 1 + 1)) : (Fq2.G2 (2 * m + 1) n).add (a, (ring (2 * m + 1 + 1)).zero) (b, (ring (2 * m + 1 + 1)).zero) = ((ring (2 * m + 1 + 1)).add a b, (ring (2 * m + 1 + 1)).zero) :=
  Prod.ext rfl (by show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero; lib_ring)

theorem e_neg (a : Zp (2 * m + 1 + 1)) : (Fq2.G2 (2 * m + 1) n).neg (a, (ring (2 * m + 1 + 1)).zero) = ((ring (2 * m + 1 + 1)).neg a, (ring (2 * m + 1 + 1)).zero) :=
  Prod.ext rfl (by show (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero; lib_ring)

theorem C_hom (x : Zp (2 * m + 1 + 1)) : ∀ k,
    C (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) k = (C (ring (2 * m + 1 + 1)) x k, (ring (2 * m + 1 + 1)).zero) ∧
    C (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) (k + 1) = (C (ring (2 * m + 1 + 1)) x (k + 1), (ring (2 * m + 1 + 1)).zero)
  | 0 => ⟨by show (Fq2.G2 (2 * m + 1) n).add ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) = ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero); rw [e_add], rfl⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_hom x k
    refine ⟨h1, ?_⟩
    show (Fq2.G2 (2 * m + 1) n).add ((Fq2.G2 (2 * m + 1) n).mul (x, (ring (2 * m + 1 + 1)).zero) (C (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) (k + 1)))
      ((Fq2.G2 (2 * m + 1) n).neg (C (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) k)) = _
    rw [h1, h0, Fq2.embed_mul, e_neg, e_add]
    rfl

theorem fd_hom (x : Zp (2 * m + 1 + 1)) : ∀ d, fd (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) d = (fd (ring (2 * m + 1 + 1)) x d, (ring (2 * m + 1 + 1)).zero)
  | 0 => rfl
  | d + 1 => by
    show (Fq2.G2 (2 * m + 1) n).add (fd (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) d) (C (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) (d + 1)) = _
    rw [fd_hom x d, (C_hom m n x (d + 1)).1, e_add]
    rfl

theorem geo_one_hom : ∀ k, geo (Fq2.G2 (2 * m + 1) n) (Fq2.G2 (2 * m + 1) n).one k = (geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one k, (ring (2 * m + 1 + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show (Fq2.G2 (2 * m + 1) n).add (geo (Fq2.G2 (2 * m + 1) n) (Fq2.G2 (2 * m + 1) n).one k)
      (Frobenius.pw (Fq2.G2 (2 * m + 1) n) (Fq2.G2 (2 * m + 1) n).one k) = ((ring (2 * m + 1 + 1)).add (geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one k) (Frobenius.pw (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one k), (ring (2 * m + 1 + 1)).zero)
    rw [geo_one_hom k, TwoPower.pwone, TwoPower.pwone]
    show (Fq2.G2 (2 * m + 1) n).add (_, (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) = _
    rw [e_add]

theorem root_nsq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) x d = (ring (2 * m + 1 + 1)).zero)
    (hn : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) :
    Dv (j + 1 + 1) (2 * m + 1 + 1 + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  generalize hDD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = DD at hn
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  have hzw : (Fq2.G2 (2 * m + 1) DD).mul ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (Fq2.G2 (2 * m + 1) DD).one := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).neg i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul x i)) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hsum : (Fq2.G2 (2 * m + 1) DD).add ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (x, (ring (2 * m + 1 + 1)).zero) := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i) = x
      calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).neg i) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hp := phi_fd (Fq2.G2 (2 * m + 1) DD) _ _ hzw d
  rw [hsum, fd_hom m DD x d, hf, ← hjd, show (((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) = (Fq2.G2 (2 * m + 1) DD).zero from rfl,
    DetChain.mul_zero] at hp
  have hq := Fq2.pw_p1 (2 * m + 1) DD (m + 1) hpr rfl hn ((ring (2 * m + 1 + 1)).mul x i, i)
  have hN : Frobenius.pw (Fq2.G2 (2 * m + 1) DD) ((ring (2 * m + 1 + 1)).mul x i, i) (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) DD).one := by
    rw [hq]
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · rfl
  rcases key (Fq2.G2 (2 * m + 1) DD) j hl _ hp.symm _ hN with h | h
  · exact Or.inl h
  · rw [geo_one_hom] at h
    exact Or.inr (congrArg Prod.fst h)

/-- **A root of f_d in 𝔽_q** (q = 2m + 3, ℓ = 2d + 1 prime): ℓ | q − 1, ℓ | q + 1, or ℓ·1 = 0 in 𝔽_q. -/
theorem root (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j d : Nat) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : fd (ring (2 * m + 1 + 1)) x d = (ring (2 * m + 1 + 1)).zero) :
    Dv (j + 1 + 1) (2 * m + 1 + 1) ∨ Dv (j + 1 + 1) (2 * m + 1 + 1 + 1 + 1) ∨ geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  by_cases hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero
  · rcases root_sq m hpr j d hl hjd h2 x hf (ring (2 * m + 1 + 1)).zero (by rw [hD]; lib_ring) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases Euler.euler_pm m hpr _ hD with h | h
    · obtain ⟨s, hs⟩ := EulerHard.euler_hard m hpr _ h
      rcases root_sq m hpr j d hl hjd h2 x hf s hs with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
    · rcases root_nsq m hpr j d hl hjd h2 x hf h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')

end Cheb

#print axioms Cheb.root_sq
#print axioms Cheb.e_add
#print axioms Cheb.e_neg
#print axioms Cheb.C_hom
#print axioms Cheb.fd_hom
#print axioms Cheb.geo_one_hom
#print axioms Cheb.root_nsq
#print axioms Cheb.root
