/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 4. found/Pnp4 -- NP-hardness over the machine model with output.

  Tool results (they relativize; PNP_MAP.md):
    * NP over OM: a polynomial-time verifier and polynomially long certificates;
    * NP-hardness is inherited along reductions;
    * an NP-hard language in P gives P = NP (every NP language is in P);
    * contrapositive: if some NP language is outside P, no NP-hard language is in P.
  With Cook-Levin (open lemma O3) this makes "P = NP iff SAT is in P".
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp3

namespace Found.Pnp4

open Found.Pnp3

variable (M : OM)

/-- Pairing of an input and a certificate: each input bit b is written as (false, b), then
the separator (true, true), then the certificate. -/
def dbl : List Bool -> List Bool
  | [] => []
  | b :: l => false :: b :: dbl l

def enc (x w : List Bool) : List Bool := dbl x ++ (true :: true :: w)

/-- L is in NP over M: a polynomial-time verifier V on encoded pairs, and L x holds
exactly when some certificate of polynomial length is accepted. -/
def InNPo (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => Exists fun b : PE =>
    InPo M V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ V (enc x w) = true

/-- L is NP-hard: every NP language reduces to it. -/
def Hard (L : List Bool -> Bool) : Prop :=
  forall L' : List Bool -> Bool, InNPo M L' -> Red M L' L

theorem hard_trans (L L2 : List Bool -> Bool) (h : Hard M L) (r : Red M L L2) : Hard M L2 :=
  fun L' hL' => red_trans M L' L L2 (h L' hL') r

/-- An NP-hard language in P gives P = NP. -/
theorem hard_in_P (L : List Bool -> Bool) (h : Hard M L) (hP : InPo M L) :
    forall L' : List Bool -> Bool, InNPo M L' -> InPo M L' :=
  fun L' hL' => red_P M L' L (h L' hL') hP

/-- If some NP language is outside P, no NP-hard language is in P. -/
theorem sep_hard (L : List Bool -> Bool) (h : Hard M L)
    (sep : Exists fun L' : List Bool -> Bool => InNPo M L' /\ (InPo M L' -> False)) :
    InPo M L -> False :=
  fun hP => Exists.elim sep fun L' hL' => hL'.2 (hard_in_P M L h hP L' hL'.1)

/-- Two NP-hard languages in NP reduce to each other; P-membership of one is that of the
other. -/
theorem hard_equiv (L1 L2 : List Bool -> Bool) (h1 : Hard M L1) (h2 : Hard M L2)
    (n1 : InNPo M L1) (n2 : InNPo M L2) : (InPo M L1 -> InPo M L2) /\ (InPo M L2 -> InPo M L1) :=
  And.intro (fun hP => red_P M L2 L1 (h1 L2 n2) hP) (fun hP => red_P M L1 L2 (h2 L1 n1) hP)

end Found.Pnp4

#print axioms Found.Pnp4.hard_trans
#print axioms Found.Pnp4.hard_in_P
#print axioms Found.Pnp4.sep_hard
#print axioms Found.Pnp4.hard_equiv
