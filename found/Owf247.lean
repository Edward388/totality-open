/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 247. found/Owf247 -- the family hybrid law with the seed length apart from the law
  index (T332L, P5c (ii)).

  In Owf244.hyb_law_famP the law index n is also the seed length (|u| = n + 1), so the fuel of D
  is pe b at the seed length.  The candidate generators have seed lengths that are not a function
  of the security parameter alone, while the distinguisher runs with fuel pe b N at the security
  parameter.  The same proof gives the law for every seed length m with m + 1 <= pe L n
  (hyb_law_famQ), so the law index can be the security parameter N itself.
    * hyb_law_famQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf246

namespace Found.Owf247

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf9 (Gk hd tl)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (CompF)
open Found.Owf235 (GfF)
open Found.Owf236 (wF phiF x_phi encRF)
open Found.Owf244 (IsPSP QFP cf_phiFP)

theorem hyb_law_famQ (Pp : List Bool -> Prop) (Gf : List Bool -> List Bool -> List Bool) (hG : CompF (IsPSP Pp) (GfF Gf))
    (hG1 : forall (p s : List Bool), (Gf p s).length = s.length + 1) (L : PE) (D : RMN.Prog) (b : PE) :
    Exists fun D' : RMN.Prog => Exists fun b' : PE =>
      forall n m p j r a u, Pp p -> p.length + (j + 1 + r.length) <= pe L n -> u.length = m + 1 -> m + 1 <= pe L n ->
        Found.Owf3.acc RMN D' (pe b' n) (enc u (encRF n p j r a)) =
          Found.Owf3.acc RMN D (pe b n) (enc (r ++ hd u :: Gk (Gf p) j (tl u)) a) := by
  let c : PE := .add (.add (.mul (.c 2) L) .x) (.c 4)
  have ⟨D', b', h⟩ := Found.Owf234.law_adv (QFP Pp) (phiF Gf) (cf_phiFP Pp Gf hG hG1) c D b
  refine Exists.intro D' (Exists.intro b' (fun n m p j r a u hpp hb hu hmn => ?_))
  have hu' : u.length <= pe c n := by
    rw [hu]
    show m + 1 <= 2 * pe L n + n + 4
    have t : pe L n <= 2 * pe L n + n + 4 := Nat.le.intro (k := pe L n + n + 4) (by
      generalize pe L n = X
      lib_nat)
    exact Nat.le_trans hmn t
  have hP : (enc p (enc (tr j) (enc r []))).length <= pe c n := by
    rw [enc_len, enc_len, enc_len, tr_len]
    show p.length + p.length + 2 + (j + j + 2 + (r.length + r.length + 2 + 0)) <= 2 * pe L n + n + 4
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_left 2 hb) (Nat.le_add_right _ n)) 4)
    generalize r.length = R
    generalize p.length = P
    lib_nat
  have e := h n u (enc p (enc (tr j) (enc r []))) a
    (Exists.intro u (Exists.intro p (Exists.intro j (Exists.intro r (And.intro rfl hpp))))) hu' hP
  refine e.trans ?_
  show Found.Owf3.acc RMN D (pe b n) (enc (phiF Gf (wF u p j r)) a) = _
  rw [x_phi, Found.Owf232.y_eq (Gf p) r u j m hu]

end Found.Owf247

#print axioms Found.Owf247.hyb_law_famQ
