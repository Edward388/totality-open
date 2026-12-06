/-
  lang/ColCert2 — T21 retry, cycle 811: **index-based column certificates and kernel vectors** (for large relation matrices).
    takeL, dropL      list slicing by hand (no library lemmas), so a column-operation step is written by positions:
                      L = takeL u L ++ L_u :: (takeL (v−u−1) (dropL (u+1) L) ++ L_v :: dropL (v+1) L), checked by rfl
    dot, Rows0, rows0_of     M·v = 0 for an integer matrix (rows as lists), from a Boolean check by rfl
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert
import W1.lib.IntRing

namespace ColCert2

def takeL {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: as => a :: takeL n as

def dropL {α : Type} : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: as => dropL n as

/-- Σ_i a_i b_i over the common length. -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- every row r of M has dot r v = 0. -/
def Rows0 (v : List Int) : List (List Int) → Prop
  | [] => True
  | r :: rs => dot r v = 0 ∧ Rows0 v rs

variable (beq : Int → Int → Bool)

def rows0B (v : List Int) : List (List Int) → Bool
  | [] => true
  | r :: rs => beq (dot r v) 0 && rows0B v rs

/-- a Boolean conjunction that is true splits into two true halves. -/
theorem band_split : ∀ (a b : Bool), (a && b) = true → a = true ∧ b = true
  | true, true, _ => And.intro rfl rfl
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem rows0_of (hbeq : ∀ a b, beq a b = true → a = b) (v : List Int) : ∀ M : List (List Int), rows0B beq v M = true → Rows0 v M
  | [], _ => True.intro
  | r :: rs, h =>
    let hh := band_split (beq (dot r v) 0) (rows0B beq v rs) h
    show dot r v = 0 ∧ Rows0 v rs from And.intro (hbeq _ _ hh.1) (rows0_of hbeq v rs hh.2)

/-- M·v = 0 and N·v = 0 give (M ++ N)·v = 0. -/
theorem rows0_app (v : List Int) : ∀ A B : List (List Int), Rows0 v A → Rows0 v B → Rows0 v (A ++ B)
  | [], _, _, hb => hb
  | r :: rs, B, ⟨h1, h2⟩, hb =>
    show dot r v = 0 ∧ Rows0 v (rs ++ B) from And.intro h1 (rows0_app v rs B h2 hb)

end ColCert2

#print axioms ColCert2.band_split
#print axioms ColCert2.rows0_of
#print axioms ColCert2.rows0_app
