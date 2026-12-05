/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 391. found/Owf391 -- the step distinguisher's input preparation is a computed map
  (T332, Liu--Pass forward for general one-way functions, C2e (b4) 3).

  The step distinguisher reads z = dI y n S Lf H L mG pw U W = <y, 1^n, 1^S, 1^Lf, 1^H, 1^L, 1^mG,
  1^pw, U, W>, where y = FG w ++ (r ++ [b']) and the rest is advice.  It cuts y into the seed s
  (S bits after 1^n 0), the value f x (Lf bits), the hash block (n+1 bits), rx (n bits), r' (S
  bits) and [b']; cuts s into hc (H bits), the guess g (L bits) and s2; reads k = val g
  (Owf305.cf_val, with pw = 2^L), i = mG - (k+1), cuts hc into aOf (k n bits), an unused n-bit
  block, ROf (i n bits) and zOf; rebuilds the hybrid seed JAT k (i+1) n aOf (rx ++ ROf) (Owf390)
  and the bits (first k hash bits) ++ rT 1 ([b'] ++ s) (1 :: r') ++ (first i bits of U); and
  outputs the tuple <f x, s2, zOf, seed, bits>:
    * dp_tr: dp j 1^M = 1^(M - j); utr; cf_tkU, cf_dpU (cuts at unary lengths);
    * dI, IsD, the stages and cf_out: CompF IsD out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf390
import found.Owf305
import found.Owf224

namespace Found.Owf391

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf20 (rT)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext fE sE fE_enc sE_enc)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf295 (val)
open Found.Owf325 (pk0 pkS)
open Found.Owf390 (JAT aIn IsAIn cf_JAT tr_succ)

theorem zsub : forall j : Nat, 0 - j = 0
  | 0 => rfl
  | j + 1 => congrArg Nat.pred (zsub j)

theorem dp_tr : forall (j M : Nat), dp j (tr M) = tr (M - j)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | j + 1, 0 => by
    show [] = tr (0 - (j + 1))
    rw [zsub]
    rfl
  | j + 1, M + 1 => by
    show dp j (tr M) = tr ((M + 1) - (j + 1))
    rw [Found.Owf379.ss, dp_tr j M]

theorem utr (l : List Bool) (j : Nat) (h : l = tr j) : l = tr l.length := by
  rw [h, tr_len]

theorem cf_tkU (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (hu : forall z, P z -> Exists fun j => h1 z = tr j) : CompF P (fun z => tk (h1 z).length (h2 z)) :=
  cf_tk2 P h1 h2 c1 c2 (fun z => (h1 z).length) (fun z hz => have ⟨j, e⟩ := hu z hz; utr _ j e)

theorem cf_dpU (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2)
    (hu : forall z, P z -> Exists fun j => h1 z = tr j) : CompF P (fun z => dp (h1 z).length (h2 z)) :=
  cf_dp2 P h1 h2 c1 c2 (fun z => (h1 z).length) (fun z hz => have ⟨j, e⟩ := hu z hz; utr _ j e)

def dI (y : List Bool) (n S Lf H L mG pw : Nat) (U W : List Bool) : List Bool :=
  enc y (enc (tr n) (enc (tr S) (enc (tr Lf) (enc (tr H) (enc (tr L) (enc (tr mG) (enc (tr pw) (enc U (enc W [])))))))))

theorem tup_dI (y : List Bool) (n S Lf H L mG pw : Nat) (U W : List Bool) : IsTupF 10 (dI y n S Lf H L mG pw U W) :=
  tup_enc 9 _ _ (tup_enc 8 _ _ (tup_enc 7 _ _ (tup_enc 6 _ _ (tup_enc 5 _ _ (tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _
    (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro)))))))))

section
variable (y : List Bool) (n S Lf H L mG pw : Nat) (U W : List Bool)
theorem e0 : pk 0 (dI y n S Lf H L mG pw U W) = y := pk0 _ _
theorem e1 : pk 1 (dI y n S Lf H L mG pw U W) = tr n := by unfold dI; rw [pkS, pk0]
theorem e2 : pk 2 (dI y n S Lf H L mG pw U W) = tr S := by unfold dI; rw [pkS, pkS, pk0]
theorem e3 : pk 3 (dI y n S Lf H L mG pw U W) = tr Lf := by unfold dI; rw [pkS, pkS, pkS, pk0]
theorem e4 : pk 4 (dI y n S Lf H L mG pw U W) = tr H := by unfold dI; rw [pkS, pkS, pkS, pkS, pk0]
theorem e5 : pk 5 (dI y n S Lf H L mG pw U W) = tr L := by unfold dI; rw [pkS, pkS, pkS, pkS, pkS, pk0]
theorem e6 : pk 6 (dI y n S Lf H L mG pw U W) = tr mG := by unfold dI; rw [pkS, pkS, pkS, pkS, pkS, pkS, pk0]
theorem e7 : pk 7 (dI y n S Lf H L mG pw U W) = tr pw := by unfold dI; rw [pkS, pkS, pkS, pkS, pkS, pkS, pkS, pk0]
theorem e8 : pk 8 (dI y n S Lf H L mG pw U W) = U := by unfold dI; rw [pkS, pkS, pkS, pkS, pkS, pkS, pkS, pkS, pk0]
theorem e9 : pk 9 (dI y n S Lf H L mG pw U W) = W := by
  unfold dI; rw [pkS, pkS, pkS, pkS, pkS, pkS, pkS, pkS, pkS, pk0]
end

/-! ## The stages -/

def n1 (z : List Bool) : List Bool := pk 1 z ++ tr 1
def sS (z : List Bool) : List Bool := tk (pk 2 z).length (dp (n1 z).length (pk 0 z))
def y1 (z : List Bool) : List Bool := dp (pk 2 z).length (dp (n1 z).length (pk 0 z))
def fX (z : List Bool) : List Bool := tk (pk 3 z).length (y1 z)
def y2 (z : List Bool) : List Bool := dp (pk 3 z).length (y1 z)
def hS (z : List Bool) : List Bool := tk (n1 z).length (y2 z)
def y3 (z : List Bool) : List Bool := dp (n1 z).length (y2 z)
def rX (z : List Bool) : List Bool := tk (pk 1 z).length (y3 z)
def y4 (z : List Bool) : List Bool := dp (pk 1 z).length (y3 z)
def rP (z : List Bool) : List Bool := tk (pk 2 z).length (y4 z)
def bL (z : List Bool) : List Bool := dp (pk 2 z).length (y4 z)
def hC (z : List Bool) : List Bool := tk (pk 4 z).length (sS z)
def sR (z : List Bool) : List Bool := dp (pk 4 z).length (sS z)
def gG (z : List Bool) : List Bool := tk (pk 5 z).length (sR z)
def sT (z : List Bool) : List Bool := dp (pk 5 z).length (sR z)
def kT (z : List Bool) : List Bool := tr (val (gG z))
def knT (z : List Bool) : List Bool := tr ((kT z).length * (pk 1 z).length)
def iT (z : List Bool) : List Bool := dp (kT z ++ tr 1).length (pk 6 z)
def inT (z : List Bool) : List Bool := tr ((iT z).length * (pk 1 z).length)
def aA (z : List Bool) : List Bool := tk (knT z).length (hC z)
def q1 (z : List Bool) : List Bool := dp (pk 1 z).length (dp (knT z).length (hC z))
def rO (z : List Bool) : List Bool := tk (inT z).length (q1 z)
def zO (z : List Bool) : List Bool := dp (inT z).length (q1 z)
def pP (z : List Bool) : List Bool :=
  JAT (kT z).length (iT z ++ tr 1).length (pk 1 z).length (aA z) (rX z ++ rO z)
def bitL (z : List Bool) : List Bool := rT (tr 1).length (bL z ++ sS z) (tr 1 ++ rP z)
def vV (z : List Bool) : List Bool := tk (kT z).length (hS z) ++ (bitL z ++ tk (iT z).length (pk 8 z))
def out (z : List Bool) : List Bool := enc (fX z) (enc (sT z) (enc (zO z) (enc (pP z) (enc (vV z) (enc (pk 9 z) [])))))

def IsD (z : List Bool) : Prop :=
  Exists fun y => Exists fun n => Exists fun S => Exists fun Lf => Exists fun H => Exists fun L => Exists fun mG =>
    Exists fun U => Exists fun W => z = dI y n S Lf H L mG (pow2 L) U W /\ (gG z).length = L /\ IsTupF 3 W

theorem cf_pkD (k d : Nat) (hkd : (k + 1) + d = 10) : CompF IsD (pk k) :=
  cf_mono (IsTupF (k + 1)) IsD (pk k) (cf_proj k) (fun z h => by
    have ⟨y, n, S, Lf, H, L, mG, U, W, hz, _, _⟩ := h
    have h9 := tup_dI y n S Lf H L mG (pow2 L) U W
    rw [<- hz, <- hkd] at h9
    exact Found.Owf227.tup_down d (k + 1) z h9)

theorem uD (i : Nat) (hi : forall y n S Lf H L mG pw U W, Exists fun j => pk i (dI y n S Lf H L mG pw U W) = tr j) :
    forall z, IsD z -> Exists fun j => pk i z = tr j := fun z h => by
  have ⟨y, n, S, Lf, H, L, mG, U, W, hz, _, _⟩ := h
  rw [hz]
  exact hi y n S Lf H L mG (pow2 L) U W

theorem u1 : forall z, IsD z -> Exists fun j => pk 1 z = tr j :=
  uD 1 (fun y n S Lf H L mG pw U W => Exists.intro n (e1 y n S Lf H L mG pw U W))
theorem u2 : forall z, IsD z -> Exists fun j => pk 2 z = tr j :=
  uD 2 (fun y n S Lf H L mG pw U W => Exists.intro S (e2 y n S Lf H L mG pw U W))
theorem u3 : forall z, IsD z -> Exists fun j => pk 3 z = tr j :=
  uD 3 (fun y n S Lf H L mG pw U W => Exists.intro Lf (e3 y n S Lf H L mG pw U W))
theorem u4 : forall z, IsD z -> Exists fun j => pk 4 z = tr j :=
  uD 4 (fun y n S Lf H L mG pw U W => Exists.intro H (e4 y n S Lf H L mG pw U W))
theorem u5 : forall z, IsD z -> Exists fun j => pk 5 z = tr j :=
  uD 5 (fun y n S Lf H L mG pw U W => Exists.intro L (e5 y n S Lf H L mG pw U W))
theorem u6 : forall z, IsD z -> Exists fun j => pk 6 z = tr j :=
  uD 6 (fun y n S Lf H L mG pw U W => Exists.intro mG (e6 y n S Lf H L mG pw U W))
theorem un1 : forall z, IsD z -> Exists fun j => n1 z = tr j := fun z h => by
  have ⟨j, e⟩ := u1 z h
  exact Exists.intro (j + 1) (by unfold n1; rw [e, tr_succ])
theorem ukT : forall z, IsD z -> Exists fun j => kT z = tr j := fun _ _ => Exists.intro _ rfl
theorem uk1 : forall z, IsD z -> Exists fun j => kT z ++ tr 1 = tr j := fun z _ =>
  Exists.intro _ (tr_succ (val (gG z)))
theorem uknT : forall z, IsD z -> Exists fun j => knT z = tr j := fun _ _ => Exists.intro _ rfl
theorem uinT : forall z, IsD z -> Exists fun j => inT z = tr j := fun _ _ => Exists.intro _ rfl
theorem uiT : forall z, IsD z -> Exists fun j => iT z = tr j := fun z h => by
  have ⟨j, e⟩ := u6 z h
  exact Exists.intro _ (by unfold iT; rw [e]; exact dp_tr _ j)
theorem ui1 : forall z, IsD z -> Exists fun j => iT z ++ tr 1 = tr j := fun z h => by
  have ⟨j, e⟩ := uiT z h
  exact Exists.intro (j + 1) (by rw [e, tr_succ])

def q5 (A B C D E : List Bool) : List Bool := enc A (enc B (enc C (enc D (enc E []))))
theorem r0 (A B C D E : List Bool) : pk 0 (q5 A B C D E) = A := pk0 _ _
theorem r1 (A B C D E : List Bool) : pk 1 (q5 A B C D E) = B := by unfold q5; rw [pkS, pk0]
theorem r2 (A B C D E : List Bool) : pk 2 (q5 A B C D E) = C := by unfold q5; rw [pkS, pkS, pk0]
theorem r3 (A B C D E : List Bool) : pk 3 (q5 A B C D E) = D := by unfold q5; rw [pkS, pkS, pkS, pk0]
theorem r4 (A B C D E : List Bool) : pk 4 (q5 A B C D E) = E := by unfold q5; rw [pkS, pkS, pkS, pkS, pk0]

def q6 (A B C D E F : List Bool) : List Bool := enc A (enc B (enc C (enc D (enc E (enc F [])))))

def t3 (A B C : List Bool) : List Bool := enc A (enc B (enc C []))

set_option maxHeartbeats 4000000 in
theorem cf_out : CompF IsD out := by
  have c0 := cf_pkD 0 9 rfl
  have c1 := cf_pkD 1 8 rfl
  have c2 := cf_pkD 2 7 rfl
  have c3 := cf_pkD 3 6 rfl
  have c4 := cf_pkD 4 5 rfl
  have c5 := cf_pkD 5 4 rfl
  have c6 := cf_pkD 6 3 rfl
  have c7 := cf_pkD 7 2 rfl
  have c8 := cf_pkD 8 1 rfl
  have c9 := cf_pkD 9 0 rfl
  have cO := cf_one IsD
  have cn1 : CompF IsD n1 := cf_app2 IsD _ _ c1 cO
  have cY0 : CompF IsD (fun z => dp (n1 z).length (pk 0 z)) := cf_dpU IsD n1 _ cn1 c0 un1
  have cS : CompF IsD sS := cf_tkU IsD (pk 2) _ c2 cY0 u2
  have cy1 : CompF IsD y1 := cf_dpU IsD (pk 2) _ c2 cY0 u2
  have cfX : CompF IsD fX := cf_tkU IsD (pk 3) _ c3 cy1 u3
  have cy2 : CompF IsD y2 := cf_dpU IsD (pk 3) _ c3 cy1 u3
  have chS : CompF IsD hS := cf_tkU IsD n1 _ cn1 cy2 un1
  have cy3 : CompF IsD y3 := cf_dpU IsD n1 _ cn1 cy2 un1
  have crX : CompF IsD rX := cf_tkU IsD (pk 1) _ c1 cy3 u1
  have cy4 : CompF IsD y4 := cf_dpU IsD (pk 1) _ c1 cy3 u1
  have crP : CompF IsD rP := cf_tkU IsD (pk 2) _ c2 cy4 u2
  have cbL : CompF IsD bL := cf_dpU IsD (pk 2) _ c2 cy4 u2
  have chC : CompF IsD hC := cf_tkU IsD (pk 4) _ c4 cS u4
  have csR : CompF IsD sR := cf_dpU IsD (pk 4) _ c4 cS u4
  have cgG : CompF IsD gG := cf_tkU IsD (pk 5) _ c5 csR u5
  have csT : CompF IsD sT := cf_dpU IsD (pk 5) _ c5 csR u5
  have ckT : CompF IsD kT := by
    have cq := cf_comp IsD Found.Owf305.IsQ (fun z => enc (gG z) (pk 7 z)) _ (cf_cons2 IsD _ _ cgG c7)
      Found.Owf305.cf_val (fun z h => by
        have ⟨y, n, S, Lf, H, L, mG, U, W, hz, hg, _⟩ := h
        refine Exists.intro (gG z) ?_
        rw [hg]
        rw [hz, e7])
    exact cf_ext IsD _ _ cq (fun z _ => by
      show tr (val (gG z)) = tr (val (fE (enc (gG z) (pk 7 z))))
      rw [fE_enc])
  have cknT : CompF IsD knT := cf_mul2 IsD (pk 1) kT c1 ckT (fun z => (pk 1 z).length) (fun z => (kT z).length)
    (fun z h => have ⟨j, e⟩ := u1 z h; utr _ j e) (fun z h => have ⟨j, e⟩ := ukT z h; utr _ j e)
  have ck1 : CompF IsD (fun z => kT z ++ tr 1) := cf_app2 IsD _ _ ckT cO
  have ciT : CompF IsD iT := cf_dpU IsD (fun z => kT z ++ tr 1) _ ck1 c6 uk1
  have cinT : CompF IsD inT := cf_mul2 IsD (pk 1) iT c1 ciT (fun z => (pk 1 z).length) (fun z => (iT z).length)
    (fun z h => have ⟨j, e⟩ := u1 z h; utr _ j e) (fun z h => have ⟨j, e⟩ := uiT z h; utr _ j e)
  have caA : CompF IsD aA := cf_tkU IsD knT _ cknT chC uknT
  have cq0 : CompF IsD (fun z => dp (knT z).length (hC z)) := cf_dpU IsD knT _ cknT chC uknT
  have cq1 : CompF IsD q1 := cf_dpU IsD (pk 1) _ c1 cq0 u1
  have crO : CompF IsD rO := cf_tkU IsD inT _ cinT cq1 uinT
  have czO : CompF IsD zO := cf_dpU IsD inT _ cinT cq1 uinT
  have ci1 : CompF IsD (fun z => iT z ++ tr 1) := cf_app2 IsD _ _ ciT cO
  have cpP : CompF IsD pP := by
    have cIn : CompF IsD (fun z => q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1)) :=
      cf_cons2 IsD _ _ ckT (cf_cons2 IsD _ _ c1 (cf_cons2 IsD _ _ caA (cf_cons2 IsD _ _ (cf_app2 IsD _ _ crX crO)
        (cf_cons2 IsD _ _ ci1 (Found.Owf222.cf_nil IsD)))))
    have cJ := cf_comp IsD IsAIn _ _ cIn cf_JAT (fun z h => by
      have ⟨a, ea⟩ := ukT z h
      have ⟨b, eb⟩ := u1 z h
      have ⟨c, ec⟩ := ui1 z h
      show Exists fun m => Exists fun n => Exists fun a' => Exists fun R => Exists fun i =>
        q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1) = aIn m n a' R i
      rw [ea, eb, ec]
      exact Exists.intro a (Exists.intro b (Exists.intro _ (Exists.intro _ (Exists.intro c rfl)))))
    exact cf_ext IsD _ _ cJ (fun z _ => by
      show JAT (kT z).length (iT z ++ tr 1).length (pk 1 z).length (aA z) (rX z ++ rO z) =
        JAT (pk 0 (q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1))).length
          (pk 4 (q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1))).length
          (pk 1 (q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1))).length
          (pk 2 (q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1)))
          (pk 3 (q5 (kT z) (pk 1 z) (aA z) (rX z ++ rO z) (iT z ++ tr 1)))
      rw [r0, r1, r2, r3, r4])
  have cbit : CompF IsD bitL := by
    have cIn : CompF IsD (fun z => t3 (tr 1) (bL z ++ sS z) (tr 1 ++ rP z)) :=
      cf_cons2 IsD _ _ cO (cf_cons2 IsD _ _ (cf_app2 IsD _ _ cbL cS) (cf_cons2 IsD _ _ (cf_app2 IsD _ _ cO crP)
        (Found.Owf222.cf_nil IsD)))
    have cR := cf_comp IsD Found.Owf224.IsRT _ _ cIn Found.Owf224.cf_rT (fun z _ =>
      Exists.intro 1 (Exists.intro _ (Exists.intro _ rfl)))
    exact cf_ext IsD _ _ cR (fun z _ => by
      show rT (tr 1).length (bL z ++ sS z) (tr 1 ++ rP z) =
        rT (fE (t3 (tr 1) (bL z ++ sS z) (tr 1 ++ rP z))).length (fE (sE (t3 (tr 1) (bL z ++ sS z) (tr 1 ++ rP z))))
          (fE (sE (sE (t3 (tr 1) (bL z ++ sS z) (tr 1 ++ rP z)))))
      unfold t3
      rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc])
  have ctk : CompF IsD (fun z => tk (kT z).length (hS z)) := cf_tkU IsD kT _ ckT chS ukT
  have ctU : CompF IsD (fun z => tk (iT z).length (pk 8 z)) := cf_tkU IsD iT _ ciT c8 uiT
  have cvV : CompF IsD vV := cf_app2 IsD _ _ ctk (cf_app2 IsD _ _ cbit ctU)
  exact cf_cons2 IsD _ _ cfX (cf_cons2 IsD _ _ csT (cf_cons2 IsD _ _ czO (cf_cons2 IsD _ _ cpP
    (cf_cons2 IsD _ _ cvV (cf_cons2 IsD _ _ c9 (Found.Owf222.cf_nil IsD))))))

end Found.Owf391

#print axioms Found.Owf391.zsub
#print axioms Found.Owf391.dp_tr
#print axioms Found.Owf391.cf_tkU
#print axioms Found.Owf391.cf_dpU
#print axioms Found.Owf391.cf_pkD
#print axioms Found.Owf391.e9
#print axioms Found.Owf391.cf_out
