/-
  lang/ColCert5 — T21, cycle 819: **kernel vectors modulo p** (p-torsion certificates for H₁ = ℤ^cols / rows).
    RowsP p f M    every row r of M has dot r f ≡ 0 (mod p), i.e. (dot r f) % p = 0
    rowsP_of       from a Boolean check by rfl;  rowsP_app for concatenation
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert2

namespace ColCert5

/-- every row r of M has dot r f ≡ 0 (mod p). -/
def RowsP (p : Int) (f : List Int) : List (List Int) → Prop
  | [] => True
  | r :: rs => ColCert2.dot r f % p = 0 ∧ RowsP p f rs

variable (beq : Int → Int → Bool)

def rowsPB (p : Int) (f : List Int) : List (List Int) → Bool
  | [] => true
  | r :: rs => beq (ColCert2.dot r f % p) 0 && rowsPB p f rs

theorem rowsP_of (hbeq : ∀ a b, beq a b = true → a = b) (p : Int) (f : List Int) :
    ∀ M : List (List Int), rowsPB beq p f M = true → RowsP p f M
  | [], _ => True.intro
  | r :: rs, h =>
    let hh := ColCert2.band_split (beq (ColCert2.dot r f % p) 0) (rowsPB beq p f rs) h
    show ColCert2.dot r f % p = 0 ∧ RowsP p f rs from And.intro (hbeq _ _ hh.1) (rowsP_of hbeq p f rs hh.2)

theorem rowsP_app (p : Int) (f : List Int) :
    ∀ A B : List (List Int), RowsP p f A → RowsP p f B → RowsP p f (A ++ B)
  | [], _, _, hb => hb
  | r :: rs, B, ⟨h1, h2⟩, hb =>
    show ColCert2.dot r f % p = 0 ∧ RowsP p f (rs ++ B) from And.intro h1 (rowsP_app p f rs B h2 hb)

end ColCert5

#print axioms ColCert5.rowsP_of
#print axioms ColCert5.rowsP_app
