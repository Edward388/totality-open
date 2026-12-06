/-
  lang/ColCert — T21 retry, cycle 806: **determinant certificates by column operations** (generic, every size).
  Columns are given as lists (gd L r = r-th entry, 0 past the end). An integer elimination is replayed in Lean:
    zw c Lu Lv            the list of u + c·v
    gd_zw                 gd (zw c Lu Lv) r = 1·gd Lu r + c·gd Lv r   (all r)
    stepR, stepL          replacing the column Lu by zw c Lu Lv keeps det, when the column Lv stands right / left of it
                          (DetNChain.det_congr + DetColOp)
    z0B, triB, tri_of     a Boolean check of the lower-triangular shape, sound for any equality test beq
  With DetTri.det_tri the final triangular list gives det = product of the diagonal, evaluated by rfl.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.DetColOp
import W1.lang.DetTri

namespace ColCert

open DetChain DetN DetTri DetColOp

variable {R : Type} (K : CRing R)

def gd : List R → Nat → R
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: as, r + 1 => gd as r

def zw (c : R) : List R → List R → List R
  | a :: as, b :: bs => K.add (K.mul K.one a) (K.mul c b) :: zw c as bs
  | as, [] => as
  | [], b :: bs => K.add (K.mul K.one K.zero) (K.mul c b) :: zw c [] bs

theorem gd_zw (c : R) : ∀ (Lu Lv : List R) (r : Nat),
    gd K (zw K c Lu Lv) r = K.add (K.mul K.one (gd K Lu r)) (K.mul c (gd K Lv r))
  | _ :: _, _ :: _, 0 => rfl
  | _ :: as, _ :: bs, r + 1 => gd_zw c as bs r
  | [], [], r => by show K.zero = K.add (K.mul K.one K.zero) (K.mul c K.zero); lib_ring
  | a :: as, [], r => by
    show gd K (a :: as) r = K.add (K.mul K.one (gd K (a :: as) r)) (K.mul c K.zero)
    lib_ring
  | [], _ :: _, 0 => rfl
  | [], _ :: bs, r + 1 => gd_zw c [] bs r

theorem stepR (n : Nat) (P Q1 Q2 : List (Nat → R)) (Lu Lv : List R) (c : R)
    (hl : (P ++ gd K Lu :: (Q1 ++ gd K Lv :: Q2)).length = n) :
    det K n (P ++ gd K (zw K c Lu Lv) :: (Q1 ++ gd K Lv :: Q2)) = det K n (P ++ gd K Lu :: (Q1 ++ gd K Lv :: Q2)) := by
  rw [det_congr K n _ (P ++ clin K K.one (gd K Lu) c (gd K Lv) :: (Q1 ++ gd K Lv :: Q2))
    (peq_app n P P _ _ (peq_refl n P)
      (show PeqB n (gd K (zw K c Lu Lv) :: (Q1 ++ gd K Lv :: Q2)) (clin K K.one (gd K Lu) c (gd K Lv) :: (Q1 ++ gd K Lv :: Q2)) from
        ⟨fun r _ => gd_zw K c Lu Lv r, peq_refl n _⟩))]
  exact colop_right K n P Q1 Q2 (gd K Lu) (gd K Lv) c hl

theorem stepL (n : Nat) (P1 P2 Q : List (Nat → R)) (Lu Lv : List R) (c : R)
    (hl : ((P1 ++ gd K Lv :: P2) ++ gd K Lu :: Q).length = n) :
    det K n ((P1 ++ gd K Lv :: P2) ++ gd K (zw K c Lu Lv) :: Q) = det K n ((P1 ++ gd K Lv :: P2) ++ gd K Lu :: Q) := by
  rw [det_congr K n _ ((P1 ++ gd K Lv :: P2) ++ clin K K.one (gd K Lu) c (gd K Lv) :: Q)
    (peq_app n (P1 ++ gd K Lv :: P2) (P1 ++ gd K Lv :: P2) _ _ (peq_refl n _)
      (show PeqB n (gd K (zw K c Lu Lv) :: Q) (clin K K.one (gd K Lu) c (gd K Lv) :: Q) from
        ⟨fun r _ => gd_zw K c Lu Lv r, peq_refl n Q⟩))]
  exact colop_left K n P1 P2 Q (gd K Lu) (gd K Lv) c hl

variable (beq : R → R → Bool)

def z0B : List (Nat → R) → Bool
  | [] => true
  | d :: ds => beq (d 0) K.zero && z0B ds

def triB : Nat → List (Nat → R) → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, _ :: cs => z0B K beq cs && triB n (cs.map shc)

theorem z0_of (hbeq : ∀ a b, beq a b = true → a = b) : ∀ cs : List (Nat → R), z0B K beq cs = true → Z0 K cs
  | [], _ => trivial
  | d :: ds, h => by
    have h2 : (beq (d 0) K.zero && z0B K beq ds) = true := h
    cases hb : beq (d 0) K.zero with
    | false =>
      rw [hb] at h2
      have h' : false = true := h2
      exact Bool.noConfusion h'
    | true =>
      rw [hb] at h2
      exact ⟨hbeq _ _ hb, z0_of hbeq ds h2⟩

theorem tri_of (hbeq : ∀ a b, beq a b = true → a = b) : ∀ (n : Nat) (cs : List (Nat → R)), triB K beq n cs = true → Tri K n cs
  | 0, _, _ => trivial
  | _ + 1, [], _ => trivial
  | n + 1, _ :: cs, h => by
    have h2 : (z0B K beq cs && triB K beq n (cs.map shc)) = true := h
    cases hb : z0B K beq cs with
    | false =>
      rw [hb] at h2
      have h' : false = true := h2
      exact Bool.noConfusion h'
    | true =>
      rw [hb] at h2
      exact ⟨z0_of K beq hbeq cs hb, tri_of hbeq n (cs.map shc) h2⟩

end ColCert

#print axioms ColCert.gd_zw
#print axioms ColCert.stepR
#print axioms ColCert.stepL
#print axioms ColCert.z0_of
#print axioms ColCert.tri_of
