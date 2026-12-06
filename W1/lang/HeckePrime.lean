/-
  lang/HeckePrime — G3 (T43): the Hecke coefficients of ℚ(i) at prime powers of a split p, c_{p^k} = Σ_{j+l=k} π^j π̄^l.

  p = a² + b² prime, π = a + bi primary, π̄ = a − bi. In ℤ[i] (pairs, HeckeMult):
    toGI_pow, coprime_pi   π and π̄ are coprime (gcd of norm 1: norm p would make π̄ an associate of π, impossible for p odd prime)
    distinct               π^j π̄^l = π^{j'} π̄^{l'}, j + l = j' + l' ⇒ (j, l) = (j', l')     (Euclid's lemma)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckeMult
import W1.lang.ThetaCoef

namespace HeckePrime

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain Frobenius LibGcd

variable (P : Nat)

theorem toGI_pow (x : Int × Int) : ∀ j, toGI (pw (Cyclo4.cyc4 LibInt.intR) x j) = gpow (toGI x) j
  | 0 => rfl
  | j + 1 => by
    show toGI ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) x j) x) = gmul (gpow (toGI x) j) (toGI x)
    rw [toGI_mul, toGI_pow x j]

theorem odd_a (a b : Int) (hπ : Prim (a, b)) : ∃ w c, a = 2 * w + 1 ∧ b = 2 * c := by
  match hπ with
  | ⟨⟨c, hc⟩, ⟨e, he⟩⟩ =>
    have hb : b = 2 * c := hc
    have ha : a + b - 1 = 4 * e := he
    exact ⟨2 * e - c, c, by rw [show a = (a + b - 1) - b + 1 by lib_int, ha, hb]; lib_int, hb⟩

theorem gn_pos_ne (z : Int × Int) (N : Nat) (h : gn z = Int.ofNat (N + 1)) : gn z ≠ 0 := by
  rw [h]; exact fun e => Nat.noConfusion (Int.ofNat.inj e)

theorem nrm_of (z : Int × Int) (N : Nat) (h : gn z = Int.ofNat N) : nrm z = N := Int.ofNat.inj (by rw [nrm_cast]; exact h)

/-- **π and π̄ are coprime.** -/
theorem coprime_pi (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) : ∃ X Y, (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul X (a, b)) ((Cyclo4.cyc4 LibInt.intR).mul Y (a, -b)) = (Cyclo4.cyc4 LibInt.intR).one := by
  have gπ : gn (a, b) = Int.ofNat (P + 1 + 1) := hab
  have gπb : gn (a, -b) = Int.ofNat (P + 1 + 1) := by show a * a + -b * -b = _; rw [← hab]; lib_int
  match gcd_exists _ (a, b) (a, -b) (Nat.le_refl _) with
  | ⟨d, x, y, hd, ⟨c, hc⟩, ⟨c', hc'⟩⟩ =>
    have hdc : nrm (a, b) = nrm d * nrm c := Int.ofNat.inj (by
      show Int.ofNat (nrm (a, b)) = Int.ofNat (nrm d) * Int.ofNat (nrm c)
      rw [nrm_cast, nrm_cast, nrm_cast, ← GaussEuclid.norm_mul, ← hc])
    have hdc' : nrm (a, -b) = nrm d * nrm c' := Int.ofNat.inj (by
      show Int.ofNat (nrm (a, -b)) = Int.ofNat (nrm d) * Int.ofNat (nrm c')
      rw [nrm_cast, nrm_cast, nrm_cast, ← GaussEuclid.norm_mul, ← hc'])
    rw [nrm_of _ _ gπ] at hdc
    rw [nrm_of _ _ gπb] at hdc'
    cases hp (nrm d) ⟨nrm c, by rw [hdc]; lib_nat⟩ with
    | inl h1 =>
      have gd : gn d = 1 := by rw [← nrm_cast, h1]; rfl
      refine ⟨(Cyclo4.cyc4 LibInt.intR).mul (cj d) x, (Cyclo4.cyc4 LibInt.intR).mul (cj d) y, ?_⟩
      rw [show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (cj d) x) (a, b)) ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (cj d) y) (a, -b)) = (Cyclo4.cyc4 LibInt.intR).mul (cj d) ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul x (a, b)) ((Cyclo4.cyc4 LibInt.intR).mul y (a, -b))) by lib_ring,
        ← hd, (Cyclo4.cyc4 LibInt.intR).mul_comm, mul_cj, gd]; rfl
    | inr h1 =>
      exfalso
      have nc : nrm c = 1 := by
        have : (P + 1 + 1) * nrm c = (P + 1 + 1) * 1 := by
          calc (P + 1 + 1) * nrm c = nrm d * nrm c := by rw [h1]
            _ = P + 1 + 1 := hdc.symm
            _ = (P + 1 + 1) * 1 := by lib_nat
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
      have nc' : nrm c' = 1 := by
        have : (P + 1 + 1) * nrm c' = (P + 1 + 1) * 1 := by
          calc (P + 1 + 1) * nrm c' = nrm d * nrm c' := by rw [h1]
            _ = P + 1 + 1 := hdc'.symm
            _ = (P + 1 + 1) * 1 := by lib_nat
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
      have gc : gn c = 1 := by rw [← nrm_cast, nc]; rfl
      have gc' : gn c' = 1 := by rw [← nrm_cast, nc']; rfl
      -- π̄ = π · u with u = c' c̄
      have hu : (a, -b) = (Cyclo4.cyc4 LibInt.intR).mul (a, b) ((Cyclo4.cyc4 LibInt.intR).mul c' (cj c)) := by
        have e1 : (Cyclo4.cyc4 LibInt.intR).mul c (cj c) = (Cyclo4.cyc4 LibInt.intR).one := by rw [mul_cj, gc]; rfl
        rw [hc', hc, show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul d c) ((Cyclo4.cyc4 LibInt.intR).mul c' (cj c)) = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul d c') ((Cyclo4.cyc4 LibInt.intR).mul c (cj c)) by lib_ring, e1]; lib_ring
      have hU : IsUnit (toGI ((Cyclo4.cyc4 LibInt.intR).mul c' (cj c))) := norm_one _ (by
        show gn ((Cyclo4.cyc4 LibInt.intR).mul c' (cj c)) = 1; rw [GaussEuclid.norm_mul, gn_cj, gc, gc']; rfl)
      match odd_a a b hπ with
      | ⟨w, cc, ha, hb⟩ =>
      generalize (Cyclo4.cyc4 LibInt.intR).mul c' (cj c) = u at hu hU
      have hu1 := congrArg Prod.fst hu
      have hu2 := congrArg Prod.snd hu
      rcases hU with h | h | h | h
      · have e := toGI_inj u (1, 0) h
        rw [e] at hu2
        change -b = a * 0 + b * 1 at hu2
        have hb0 : b = 0 := QChar.int_two_zero b (by rw [show b + b = b - -b by lib_int, hu2]; lib_int)
        rw [hb0] at hab
        have hsq : Int.natAbs a * Int.natAbs a = P + 1 + 1 := Int.ofNat.inj (by rw [nas, ← hab]; lib_int)
        cases hp (Int.natAbs a) ⟨Int.natAbs a, hsq.symm⟩ with
        | inl h1' => rw [h1'] at hsq; exact Nat.noConfusion (Nat.succ.inj hsq).symm
        | inr h1' =>
          rw [h1'] at hsq
          have : (P + 1 + 1) * (P + 1 + 1) = (P + 1 + 1) * 1 := hsq.trans (Nat.mul_one _).symm
          have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
          exact Nat.noConfusion (Nat.succ.inj this)
      · have e := toGI_inj u (-1, 0) h
        rw [e] at hu1
        change a = a * -1 + -(b * 0) at hu1
        have h0 : a = 0 := QChar.int_two_zero a (by rw [show a + a = a - (a * -1 + -(b * 0)) by lib_int, ← hu1]; lib_int)
        rw [ha] at h0
        exact int_odd_ne_even w 0 (h0.trans rfl)
      · have e := toGI_inj u (0, 1) h
        rw [e] at hu1
        change a = a * 0 + -(b * 1) at hu1
        rw [ha, hb] at hu1
        exact int_odd_ne_even w (-cc) (by rw [hu1]; lib_int)
      · have e := toGI_inj u (0, -1) h
        rw [e] at hu1
        change a = a * 0 + -(b * -1) at hu1
        rw [ha, hb] at hu1
        exact int_odd_ne_even w cc (by rw [hu1]; lib_int)

theorem ipow_ne (x : Int) (hx : x ≠ 0) : ∀ j, ipow x j ≠ 0
  | 0 => fun e => Nat.noConfusion (Int.ofNat.inj (show Int.ofNat 1 = Int.ofNat 0 from e))
  | j + 1 => fun e => by
    cases int_noZD _ _ e with
    | inl h => exact ipow_ne x hx j h
    | inr h => exact hx h

theorem gn_pw (z : Int × Int) (j : Nat) : gn (pw (Cyclo4.cyc4 LibInt.intR) z j) = ipow (gn z) j := by
  rw [← gnorm_toGI, toGI_pow]; exact ThetaCoef.gnorm_pow _ j

theorem cancel_pw (z : Int × Int) (hz : gn z = Int.ofNat (P + 1 + 1)) (j : Nat) (A B : Int × Int)
    (h : (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) A = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) B) : A = B := by
  have h0 : (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).neg B)) = (Cyclo4.cyc4 LibInt.intR).zero := by
    rw [show (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).neg B)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) A) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) B)) by lib_ring, h]; lib_ring
  have := cancel_left _ _ (by rw [gn_pw, hz]; exact ipow_ne _ (fun e => Nat.noConfusion (Int.ofNat.inj e)) j) h0
  calc A = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).add A ((Cyclo4.cyc4 LibInt.intR).neg B)) B := by lib_ring
    _ = B := by rw [this]; lib_ring

theorem no_div (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) : ∀ d, Dvd' (a, b) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) d) → False
  | 0, ⟨c, hc⟩ => by
    have : gn (a, b) * gn c = 1 := by rw [← GaussEuclid.norm_mul, ← hc]; rfl
    cases int_unit _ _ this with
    | inl h => rw [show gn (a, b) = Int.ofNat (P + 1 + 1) from hab] at h; exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))
    | inr h => rw [show gn (a, b) = Int.ofNat (P + 1 + 1) from hab] at h; exact Int.noConfusion h
  | d + 1, h => by
    match coprime_pi P hp a b hab hπ with
    | ⟨X, Y, hXY⟩ =>
      exact no_div hp a b hab hπ d (euclid_coprime _ _ _ X Y hXY (by
        rw [show (Cyclo4.cyc4 LibInt.intR).mul (a, -b) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) d) = pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (d + 1) by show _ = (Cyclo4.cyc4 LibInt.intR).mul _ _; lib_ring]; exact h))

theorem distinct_lt (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (j d l' : Nat) (h : (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (l' + 1 + d)) = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) (j + 1 + d)) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l')) : False := by
  have gπb : gn (a, -b) = Int.ofNat (P + 1 + 1) := by show a * a + -b * -b = _; rw [← hab]; lib_int
  rw [show l' + 1 + d = l' + (1 + d) by lib_nat, HasseCM.pw_add' (Cyclo4.cyc4 LibInt.intR) (a, -b) l' (1 + d),
    show j + 1 + d = j + (1 + d) by lib_nat, HasseCM.pw_add' (Cyclo4.cyc4 LibInt.intR) (a, b) j (1 + d)] at h
  have h' : (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l') (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (1 + d)))
      = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l') (pw (Cyclo4.cyc4 LibInt.intR) (a, b) (1 + d))) := by
    calc _ = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l') (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (1 + d))) := rfl
      _ = (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) (pw (Cyclo4.cyc4 LibInt.intR) (a, b) (1 + d))) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l') := h
      _ = _ := by lib_ring
  have h1 := cancel_pw P (a, b) hab j _ _ h'
  have h2 := cancel_pw P (a, -b) gπb l' _ _ h1
  apply no_div P hp a b hab hπ (1 + d)
  refine ⟨pw (Cyclo4.cyc4 LibInt.intR) (a, b) d, ?_⟩
  rw [h2, show 1 + d = d + 1 by lib_nat]; show (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) d) (a, b) = _; lib_ring

/-- **π^j π̄^l are distinct.** -/
theorem distinct (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (j l j' l' : Nat) (hs : j + l = j' + l')
    (he : (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l) = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) j') (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) l')) : j = j' ∧ l = l' := by
  cases Nat.lt_or_ge j j' with
  | inl hlt =>
    exfalso
    match le_dest hlt with
    | ⟨d, hd⟩ =>
      have hl : l = l' + 1 + d := LibInt.nadd_right_cancel j (by rw [show l + j = j + l by lib_nat, hs, hd]; lib_nat)
      rw [hd, hl] at he
      exact distinct_lt P hp a b hab hπ j d l' he
  | inr hge =>
    cases Nat.lt_or_ge j' j with
    | inl hlt =>
      exfalso
      match le_dest hlt with
      | ⟨d, hd⟩ =>
        have hl : l' = l + 1 + d := LibInt.nadd_right_cancel j' (by rw [show l' + j' = j' + l' by lib_nat, ← hs, hd]; lib_nat)
        rw [hd, hl] at he
        exact distinct_lt P hp a b hab hπ j' d l he.symm
    | inr hle =>
      have e : j = j' := Nat.le_antisymm hle hge
      exact ⟨e, LibInt.nadd_right_cancel j (by rw [show l + j = j + l by lib_nat, hs, e]; lib_nat)⟩

def Wl : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | k + 1 => (Wl k).map (fun x => (x.1 + 1, x.2)) ++ [(0, k + 1)]

def allk (k : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | x :: xs => x.1 + x.2 = k ∧ allk k xs

theorem allk_append (k : Nat) : ∀ l1 l2 : List (Nat × Nat), allk k l1 → allk k l2 → allk k (l1 ++ l2)
  | [], _, _, h2 => h2
  | _ :: xs, l2, ⟨hx, h1⟩, h2 => ⟨hx, allk_append k xs l2 h1 h2⟩

theorem allk_map (k : Nat) : ∀ l : List (Nat × Nat), allk k l → allk (k + 1) (l.map (fun x => (x.1 + 1, x.2)))
  | [], _ => trivial
  | x :: xs, ⟨hx, h⟩ => ⟨by show x.1 + 1 + x.2 = k + 1; rw [← hx]; lib_nat, allk_map k xs h⟩

theorem allk_Wl : ∀ k, allk k (Wl k)
  | 0 => ⟨rfl, trivial⟩
  | k + 1 => allk_append (k + 1) _ _ (allk_map k _ (allk_Wl k)) ⟨by show 0 + (k + 1) = k + 1; lib_nat, trivial⟩

theorem sumK_ext_all {R : Type} (Rg : CRing R) (k : Nat) (f g : Nat × Nat → R) (h : ∀ x : Nat × Nat, x.1 + x.2 = k → f x = g x) :
    ∀ l : List (Nat × Nat), allk k l → sumK Rg f l = sumK Rg g l
  | [], _ => rfl
  | x :: xs, ⟨hx, hl⟩ => by
    show Rg.add (f x) (sumK Rg f xs) = Rg.add (g x) (sumK Rg g xs)
    rw [h x hx, sumK_ext_all Rg k f g h xs hl]

theorem zsumR {R : Type} (Rg : CRing R) {A : Type} : ∀ l : List A, sumK Rg (fun _ => Rg.zero) l = Rg.zero
  | [] => rfl
  | _ :: l => by show Rg.add Rg.zero _ = _; rw [zsumR Rg l]; exact Rg.zero_add _

theorem count_Wl {R : Type} (Rg : CRing R) : ∀ k (j l : Nat), j + l = k → sumK Rg (fun x => delta Rg x (j, l)) (Wl k) = Rg.one
  | 0, j, l, h => by
    have hj : j = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right j l) (Nat.le_of_eq h)) (Nat.zero_le _)
    have hl : l = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left l j) (Nat.le_of_eq h)) (Nat.zero_le _)
    rw [hj, hl]
    show Rg.add (delta Rg (0, 0) (0, 0)) Rg.zero = Rg.one
    unfold delta; rw [ite_pos' _ _ rfl]; exact add_zero' Rg _
  | k + 1, j, l, h => by
    show sumK Rg (fun x => delta Rg x (j, l)) ((Wl k).map (fun x => (x.1 + 1, x.2)) ++ [(0, k + 1)]) = Rg.one
    rw [sumK_append, sumK_map]
    show Rg.add _ (Rg.add (delta Rg (0, k + 1) (j, l)) Rg.zero) = Rg.one
    match j with
    | 0 =>
      have hl : l = k + 1 := by rw [← h]; lib_nat
      rw [hl]
      have e : sumK Rg (fun x => delta Rg ((x.1 + 1, x.2) : Nat × Nat) (0, k + 1)) (Wl k) = Rg.zero := by
        rw [sumK_ext Rg _ (fun _ => Rg.zero) (fun x => by
          unfold delta; rw [ite_neg' _ _ (fun e => Nat.noConfusion (congrArg Prod.fst e))])]
        exact zsumR Rg _
      rw [e]; unfold delta; rw [ite_pos' _ _ rfl]; lib_ring
    | j0 + 1 =>
      have e : sumK Rg (fun x => delta Rg ((x.1 + 1, x.2) : Nat × Nat) (j0 + 1, l)) (Wl k) = sumK Rg (fun x => delta Rg x (j0, l)) (Wl k) :=
        sumK_ext Rg _ _ (fun x => by
          unfold delta
          by_cases hx : x = (j0, l)
          · rw [ite_pos' _ _ (show ((x.1 + 1, x.2) : Nat × Nat) = (j0 + 1, l) by rw [hx]), ite_pos' _ _ hx]
          · rw [ite_neg' _ _ (fun (e : ((x.1 + 1, x.2) : Nat × Nat) = (j0 + 1, l)) => hx (Prod.ext (show x.1 = j0 from Nat.succ.inj (congrArg Prod.fst e)) (show x.2 = l from congrArg Prod.snd e))), ite_neg' _ _ hx]) _
      rw [e, count_Wl Rg k j0 l (Nat.succ.inj (show j0 + l + 1 = k + 1 by rw [← h]; lib_nat))]
      unfold delta; rw [ite_neg' _ _ (fun e => Nat.noConfusion (congrArg Prod.fst e))]; lib_ring

def w (a b : Int) (x : Nat × Nat) : Int × Int := (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) x.1) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) x.2)
def S (a b : Int) (k : Nat) : Int × Int := sumK (Cyclo4.cyc4 LibInt.intR) (w a b) (Wl k)

theorem S_succ (a b : Int) (k : Nat) : S a b (k + 1) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (a, b) (S a b k)) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (k + 1)) := by
  show sumK (Cyclo4.cyc4 LibInt.intR) (w a b) ((Wl k).map (fun x => (x.1 + 1, x.2)) ++ [(0, k + 1)]) = _
  rw [sumK_append, sumK_map]
  unfold S; rw [mul_sumK]
  have e : sumK (Cyclo4.cyc4 LibInt.intR) (fun x => w a b ((x.1 + 1, x.2) : Nat × Nat)) (Wl k) = sumK (Cyclo4.cyc4 LibInt.intR) (fun x => (Cyclo4.cyc4 LibInt.intR).mul (a, b) (w a b x)) (Wl k) :=
    sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun x => by
      show (Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) x.1) (a, b)) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) x.2) = (Cyclo4.cyc4 LibInt.intR).mul (a, b) ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (a, b) x.1) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) x.2))
      lib_ring) _
  rw [e]
  show (Cyclo4.cyc4 LibInt.intR).add _ ((Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (k + 1))) (Cyclo4.cyc4 LibInt.intR).zero) = _
  lib_ring

/-- **Hecke recursion for S**: S_{k+2} = (π + π̄) S_{k+1} − ππ̄ S_k. -/
theorem S_rec (a b : Int) (k : Nat) :
    S a b (k + 2) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (a, b) (a, -b)) (S a b (k + 1))) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (a, b) (a, -b)) (S a b k))) := by
  have h1 := S_succ a b (k + 1)
  have h2 := S_succ a b k
  have h3 : pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (k + 1 + 1) = (Cyclo4.cyc4 LibInt.intR).mul (a, -b) (pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (k + 1)) := by show (Cyclo4.cyc4 LibInt.intR).mul _ _ = _; lib_ring
  have h4 : pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (k + 1) = (Cyclo4.cyc4 LibInt.intR).add (S a b (k + 1)) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (a, b) (S a b k))) := by rw [h2]; lib_ring
  rw [show k + 2 = k + 1 + 1 from rfl, h1, h3, h4]; lib_ring

theorem ipow_nat (p : Nat) : ∀ k, Int.ofNat (p ^ k) = ipow (Int.ofNat p) k
  | 0 => rfl
  | k + 1 => by show Int.ofNat (p ^ k * p) = ipow (Int.ofNat p) k * Int.ofNat p; rw [← ipow_nat p k]; rfl

theorem w_PD (_hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) (x : Nat × Nat) (hx : x.1 + x.2 = k) : PD ((P + 1 + 1) ^ k) (w a b x) := by
  have gπb : gn (a, -b) = Int.ofNat (P + 1 + 1) := by show a * a + -b * -b = _; rw [← hab]; lib_int
  refine ⟨?_, ?_⟩
  · unfold w; rw [GaussEuclid.norm_mul, gn_pw, gn_pw, show gn (a, b) = Int.ofNat (P + 1 + 1) from hab, gπb, ← FinPow2.ipow_add, hx, ipow_nat]
  · unfold w; apply prim_mulP
    · unfold Prim; rw [toGI_pow]; exact GaussCube.prim_pow _ hπ _
    · unfold Prim; rw [toGI_pow]; exact GaussCube.prim_pow _ (prim_conj _ hπ) _

/-- **c_{p^k} = Σ_{j+l=k} π^j π̄^l.** -/
theorem c_pk (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) : c ((P + 1 + 1) ^ k) = S a b k := by
  have hI : ∀ z, I ((P + 1 + 1) ^ k) z = sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) z (w a b x)) (Wl k) := fun z => by
    by_cases hz : PD ((P + 1 + 1) ^ k) z
    · rw [I_pos _ _ hz]
      have hN : gnorm (toGI z) = ipow (Int.ofNat (P + 1 + 1)) k := by rw [gnorm_toGI, hz.1, ipow_nat]
      match ThetaCoef.primary_only P hp a b hab hπ k (toGI z) hz.2 hN with
      | ⟨j, l, hjl, hx⟩ =>
        have hz' : z = w a b (j, l) := toGI_inj _ _ (by unfold w; rw [toGI_mul, toGI_pow, toGI_pow]; exact hx)
        rw [sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (j, l)) (fun x hxk => by
          unfold delta
          by_cases hxe : x = (j, l)
          · rw [ite_pos' _ _ hxe, ite_pos' _ _ (by rw [hz', hxe])]
          · rw [ite_neg' _ _ hxe, ite_neg' _ _ (fun e => hxe (by
              have d := distinct P hp a b hab hπ j l x.1 x.2 (hjl.trans hxk.symm) (hz'.symm.trans e)
              exact Prod.ext d.1.symm d.2.symm))]) _ (allk_Wl k),
          count_Wl (Cyclo4.cyc4 LibInt.intR) k j l hjl]
    · rw [I_neg _ _ hz]
      rw [sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ (fun _ => (Cyclo4.cyc4 LibInt.intR).zero) (fun x hxk => by
        unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact w_PD P hp a b hab hπ k x hxk))]) _ (allk_Wl k)]
      exact (zsumR (Cyclo4.cyc4 LibInt.intR) _).symm
  unfold c
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z, sumK_mul])]
  rw [sumK_swap]
  unfold S
  refine sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ _ (fun x hxk => ?_) _ (allk_Wl k)
  have hb := abs_le (w a b x) _ (w_PD P hp a b hab hπ k x hxk).1
  exact pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => z) (w a b x) _ hb.1 hb.2

/-- **The Hecke recursion for c at a split prime**: c_{p^{k+2}} = 2a c_{p^{k+1}} − p c_{p^k}, c_1 = 1, c_p = 2a. -/
theorem hecke_rec (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) :
    c ((P + 1 + 1) ^ (k + 2)) = (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (2 * a, 0) (c ((P + 1 + 1) ^ (k + 1)))) ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul (Int.ofNat (P + 1 + 1), 0) (c ((P + 1 + 1) ^ k)))) := by
  rw [c_pk P hp a b hab hπ, c_pk P hp a b hab hπ, c_pk P hp a b hab hπ, S_rec]
  have e1 : (Cyclo4.cyc4 LibInt.intR).add (a, b) (a, -b) = (2 * a, 0) := Prod.ext (by show a + a = 2 * a; lib_int) (by show b + -b = 0; lib_int)
  have e2 : (Cyclo4.cyc4 LibInt.intR).mul (a, b) (a, -b) = (Int.ofNat (P + 1 + 1), 0) := Prod.ext (by show a * a + -(b * -b) = Int.ofNat (P + 1 + 1); rw [← hab]; lib_int) (by show a * -b + b * a = 0; lib_int)
  rw [e1, e2]

theorem c_p (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) : c (P + 1 + 1) = (2 * a, 0) := by
  have := c_pk P hp a b hab hπ 1
  rw [show (P + 1 + 1) ^ 1 = P + 1 + 1 from Nat.one_mul _] at this
  rw [this, S_succ]
  have hS0 : S a b 0 = (Cyclo4.cyc4 LibInt.intR).one := by show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one (Cyclo4.cyc4 LibInt.intR).one) (Cyclo4.cyc4 LibInt.intR).zero = _; lib_ring
  rw [hS0, show pw (Cyclo4.cyc4 LibInt.intR) (a, -b) (0 + 1) = (a, -b) by show (Cyclo4.cyc4 LibInt.intR).mul (Cyclo4.cyc4 LibInt.intR).one _ = _; lib_ring,
    show (Cyclo4.cyc4 LibInt.intR).add ((Cyclo4.cyc4 LibInt.intR).mul (a, b) (Cyclo4.cyc4 LibInt.intR).one) (a, -b) = (Cyclo4.cyc4 LibInt.intR).add (a, b) (a, -b) by lib_ring]
  exact Prod.ext (by show a + a = 2 * a; lib_int) (by show b + -b = 0; lib_int)

end HeckePrime

#print axioms HeckePrime.toGI_pow
#print axioms HeckePrime.odd_a
#print axioms HeckePrime.coprime_pi
#print axioms HeckePrime.ipow_ne
#print axioms HeckePrime.gn_pw
#print axioms HeckePrime.cancel_pw
#print axioms HeckePrime.no_div
#print axioms HeckePrime.distinct_lt
#print axioms HeckePrime.distinct
#print axioms HeckePrime.allk_Wl
#print axioms HeckePrime.count_Wl
#print axioms HeckePrime.S_succ
#print axioms HeckePrime.S_rec
#print axioms HeckePrime.ipow_nat
#print axioms HeckePrime.w_PD
#print axioms HeckePrime.c_pk
#print axioms HeckePrime.hecke_rec
#print axioms HeckePrime.c_p
