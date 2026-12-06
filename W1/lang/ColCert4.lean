/-
  lang/ColCert4 — T21 retry, cycle 811: **sparse kernel certificates** for tall relation matrices.
    nthZ           the j-th entry of an integer list (0 past the end)
    sdot           a sparse row (list of (column, entry) pairs) against a dense vector
    SRows0         every sparse row kills v;  srows0_of from a Boolean check by rfl;  srows0_app for concatenation
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert2

namespace ColCert4

/-- the j-th entry of an integer list, 0 past the end. -/
def nthZ : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => nthZ as k

/-- Σ c · v_j over the pairs (j, c) of a sparse row. -/
def sdot : List (Nat × Int) → List Int → Int
  | [], _ => 0
  | (j, c) :: r, v => c * nthZ v j + sdot r v

/-- every sparse row r of M has sdot r v = 0. -/
def SRows0 (v : List Int) : List (List (Nat × Int)) → Prop
  | [] => True
  | r :: rs => sdot r v = 0 ∧ SRows0 v rs

variable (beq : Int → Int → Bool)

def srows0B (v : List Int) : List (List (Nat × Int)) → Bool
  | [] => true
  | r :: rs => beq (sdot r v) 0 && srows0B v rs

theorem srows0_of (hbeq : ∀ a b, beq a b = true → a = b) (v : List Int) :
    ∀ M : List (List (Nat × Int)), srows0B beq v M = true → SRows0 v M
  | [], _ => True.intro
  | r :: rs, h =>
    let hh := ColCert2.band_split (beq (sdot r v) 0) (srows0B beq v rs) h
    show sdot r v = 0 ∧ SRows0 v rs from And.intro (hbeq _ _ hh.1) (srows0_of hbeq v rs hh.2)

/-- M·v = 0 and N·v = 0 give (M ++ N)·v = 0. -/
theorem srows0_app (v : List Int) :
    ∀ A B : List (List (Nat × Int)), SRows0 v A → SRows0 v B → SRows0 v (A ++ B)
  | [], _, _, hb => hb
  | r :: rs, B, ⟨h1, h2⟩, hb =>
    show sdot r v = 0 ∧ SRows0 v (rs ++ B) from And.intro h1 (srows0_app v rs B h2 hb)

end ColCert4

#print axioms ColCert4.srows0_of
#print axioms ColCert4.srows0_app
