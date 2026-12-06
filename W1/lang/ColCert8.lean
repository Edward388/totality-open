/-
  lang/ColCert8 — T21, cycle 820: **upper bound for |H₁| without division**: every vector is congruent, modulo the row
  lattice of M, to Σ_i (F_i · x) w_i.
    nth0_vadd, nth0_vsc, nth0_lcomb, dot_comm      coordinates of sums, multiples and combinations
    nth0_lcomb_vadd, nth0_lcomb_vsc                 combinations are linear in the coefficient list
    idN, nth0_idN                                   identity rows: Σ x_c e_c = x (first n coordinates)
    RepC, rep    if e_c = Σ_k a_ck r_k + Σ_i g_ci w_i for every c (certificate RepC, rows u = e_c), then for every x
                 Σ_c x_c e_c = Σ_k (Σ_c x_c a_ck) r_k + Σ_i (Σ_c x_c g_ci) w_i, coordinatewise
  With g_ci = F_i[c] (so Σ_c x_c g_ci = F_i · x) and d_i w_i in the row lattice, the kernel of x ↦ (F_i · x mod d_i)_i
  is exactly the row lattice (ColCert7 gives the other inclusion): H₁ ≅ ⊕ ℤ/d_i.
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert7

namespace ColCert8

open ColCert2 ColCert6

theorem nth0_vadd : ∀ (u v : List Int) (j : Nat), nth0 (vadd u v) j = nth0 u j + nth0 v j
  | [], v, j => (LibInt.i_zero_add (nth0 v j)).symm
  | x :: xs, [], j => ((LibInt.i_add_comm (nth0 (x :: xs) j) 0).trans (LibInt.i_zero_add _)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, j + 1 => nth0_vadd xs ys j

theorem nth0_vsc (c : Int) : ∀ (u : List Int) (j : Nat), nth0 (vsc c u) j = c * nth0 u j
  | [], _ => by
    show (0 : Int) = c * 0
    lib_int
  | _ :: _, 0 => rfl
  | _ :: xs, j + 1 => nth0_vsc c xs j

theorem nth0_lcomb : ∀ (cs : List Int) (ws : List (List Int)) (j : Nat),
    nth0 (lcomb cs ws) j = dot cs (ws.map (fun w => nth0 w j))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, w :: ws, j => by
    show nth0 (vadd (vsc c w) (lcomb cs ws)) j = c * nth0 w j + dot cs (ws.map (fun w => nth0 w j))
    rw [nth0_vadd, nth0_vsc, nth0_lcomb cs ws j]

theorem dot_comm : ∀ a b : List Int, dot a b = dot b a
  | [], b => (dot_nil_right b).symm
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show a * b + dot as bs = b * a + dot bs as
    rw [dot_comm as bs]
    lib_int

theorem nth0_lcomb_vadd (p q : List Int) (M : List (List Int)) (j : Nat) :
    nth0 (lcomb (vadd p q) M) j = nth0 (lcomb p M) j + nth0 (lcomb q M) j := by
  rw [nth0_lcomb, nth0_lcomb, nth0_lcomb, dot_comm (vadd p q), dot_vadd, dot_comm _ p, dot_comm _ q]

theorem nth0_lcomb_vsc (c : Int) (p : List Int) (M : List (List Int)) (j : Nat) :
    nth0 (lcomb (vsc c p) M) j = c * nth0 (lcomb p M) j := by
  rw [nth0_lcomb, nth0_lcomb, dot_comm (vsc c p), dot_vsc, dot_comm _ p]

/-! ## Identity rows -/

def zerosN : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosN n

/-- the rows e_0, …, e_(n−1) of the n × n identity matrix. -/
def idN : Nat → List (List Int)
  | 0 => []
  | n + 1 => (1 :: zerosN n) :: (idN n).map (fun r => 0 :: r)

theorem nth0_zerosN : ∀ (n j : Nat), nth0 (zerosN n) j = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, j + 1 => nth0_zerosN n j

theorem map_shift (j : Nat) : ∀ R : List (List Int),
    (R.map (fun r => 0 :: r)).map (fun w => nth0 w (j + 1)) = R.map (fun w => nth0 w j)
  | [] => rfl
  | r :: R => congrArg (nth0 r j :: ·) (map_shift j R)

theorem map_head0 : ∀ R : List (List Int), (R.map (fun r => 0 :: r)).map (fun w => nth0 w 0) = R.map (fun _ => 0)
  | [] => rfl
  | _ :: R => congrArg ((0 : Int) :: ·) (map_head0 R)

theorem dot_zeros : ∀ (xs : List Int) (R : List (List Int)), dot xs (R.map (fun _ => (0 : Int))) = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, _ :: R => by
    show x * 0 + dot xs (R.map (fun _ => (0 : Int))) = 0
    rw [dot_zeros xs R]
    lib_int

theorem nth0_idN : ∀ (n : Nat) (x : List Int) (j : Nat), nth0 (lcomb x (idN n)) j = nth0 (takeL n x) j
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, c :: xs, 0 => by
    show nth0 (vadd (vsc c (1 :: zerosN n)) (lcomb xs ((idN n).map (fun r => 0 :: r)))) 0 = c
    rw [nth0_vadd, nth0_vsc, nth0_lcomb, map_head0, dot_zeros]
    show c * 1 + 0 = c
    lib_int
  | n + 1, c :: xs, j + 1 => by
    show nth0 (vadd (vsc c (1 :: zerosN n)) (lcomb xs ((idN n).map (fun r => 0 :: r)))) (j + 1) = nth0 (takeL n xs) j
    rw [nth0_vadd, nth0_vsc, nth0_lcomb, map_shift, ← nth0_lcomb, nth0_idN n xs j]
    show c * nth0 (zerosN n) j + nth0 (takeL n xs) j = nth0 (takeL n xs) j
    rw [nth0_zerosN]
    lib_int

/-! ## The representation certificate -/

/-- row by row: Σ_k a_k r_k + Σ_i g_i w_i = u (u = e_c). -/
def RepC (M Ws : List (List Int)) : List (List Int) → List (List Int) → List (List Int) → Prop
  | [], [], [] => True
  | a :: As, g :: G, u :: U => vadd (lcomb a M) (lcomb g Ws) = u ∧ RepC M Ws As G U
  | [], [], _ :: _ => False
  | [], _ :: _, [] => False
  | [], _ :: _, _ :: _ => False
  | _ :: _, [], [] => False
  | _ :: _, [], _ :: _ => False
  | _ :: _, _ :: _, [] => False

/-- **representation**: for every coefficient list x, Σ_c x_c u_c = Σ_k (Σ_c x_c a_ck) r_k + Σ_i (Σ_c x_c g_ci) w_i. -/
theorem rep (M Ws : List (List Int)) : ∀ (As G U : List (List Int)), RepC M Ws As G U → ∀ (x : List Int) (j : Nat),
    nth0 (lcomb (lcomb x As) M) j + nth0 (lcomb (lcomb x G) Ws) j = nth0 (lcomb x U) j := by
  intro As
  induction As with
  | nil =>
    intro G U h x j
    cases G with
    | nil =>
      cases U with
      | nil => cases x <;> rfl
      | cons _ _ => exact h.elim
    | cons _ _ =>
      cases U with
      | nil => exact h.elim
      | cons _ _ => exact h.elim
  | cons a As ih =>
    intro G U h x j
    cases G with
    | nil =>
      cases U with
      | nil => exact h.elim
      | cons _ _ => exact h.elim
    | cons g G =>
      cases U with
      | nil => exact h.elim
      | cons u U =>
        cases x with
        | nil => rfl
        | cons c xs =>
          show nth0 (lcomb (vadd (vsc c a) (lcomb xs As)) M) j + nth0 (lcomb (vadd (vsc c g) (lcomb xs G)) Ws) j
            = nth0 (vadd (vsc c u) (lcomb xs U)) j
          have ih' := ih G U h.2 xs j
          have hu : nth0 u j = nth0 (lcomb a M) j + nth0 (lcomb g Ws) j := by rw [← h.1, nth0_vadd]
          rw [nth0_lcomb_vadd, nth0_lcomb_vadd, nth0_lcomb_vsc, nth0_lcomb_vsc, nth0_vadd, nth0_vsc, hu, ← ih']
          lib_int

/-- Boolean check of RepC (list equality decided by evaluation). -/
def repB (M Ws : List (List Int)) : List (List Int) → List (List Int) → List (List Int) → Bool
  | [], [], [] => true
  | a :: As, g :: G, u :: U => decide (vadd (lcomb a M) (lcomb g Ws) = u) && repB M Ws As G U
  | [], [], _ :: _ => false
  | [], _ :: _, [] => false
  | [], _ :: _, _ :: _ => false
  | _ :: _, [], [] => false
  | _ :: _, [], _ :: _ => false
  | _ :: _, _ :: _, [] => false

theorem repC_of (M Ws : List (List Int)) : ∀ (As G U : List (List Int)), repB M Ws As G U = true → RepC M Ws As G U
  | [], [], [], _ => True.intro
  | a :: As, g :: G, u :: U, h =>
    let hh := band_split (decide (vadd (lcomb a M) (lcomb g Ws) = u)) (repB M Ws As G U) h
    And.intro (of_decide_eq_true hh.1) (repC_of M Ws As G U hh.2)
  | [], [], _ :: _, h => Bool.noConfusion h
  | [], _ :: _, [], h => Bool.noConfusion h
  | [], _ :: _, _ :: _, h => Bool.noConfusion h
  | _ :: _, [], [], h => Bool.noConfusion h
  | _ :: _, [], _ :: _, h => Bool.noConfusion h
  | _ :: _, _ :: _, [], h => Bool.noConfusion h

/-- the coordinates of Σ_c x_c g_c are dot products with the columns of G. -/
theorem lcomb_col (x : List Int) (G : List (List Int)) (i : Nat) (F : List Int)
    (hF : G.map (fun g => nth0 g i) = F) : nth0 (lcomb x G) i = dot x F := by
  rw [nth0_lcomb, hF]

/-! ## The kernel: F_i · x = d_i k_i for all i ⇒ x lies in the row lattice -/

/-- (d_i k_i)_i. -/
def mulL : List Int → List Int → List Int
  | [], _ => []
  | _ :: _, [] => []
  | d :: ds, k :: ks => d * k :: mulL ds ks

/-- (d_i w_i)_i. -/
def scl : List Int → List (List Int) → List (List Int)
  | [], _ => []
  | _ :: _, [] => []
  | d :: ds, w :: ws => vsc d w :: scl ds ws

/-- g and g' agree at the n coordinates i, i + 1, …, i + n − 1. -/
def Agree : Nat → List Int → List Int → Nat → Prop
  | 0, _, _, _ => True
  | n + 1, g, g', i => nth0 g i = nth0 g' i ∧ Agree n g g' (i + 1)

/-- Σ_k V_k g_(i+k). -/
def dotN : List Int → List Int → Nat → Int
  | [], _, _ => 0
  | v :: V, g, i => v * nth0 g i + dotN V g (i + 1)

theorem dotN_nil : ∀ (V : List Int) (i : Nat), dotN V [] i = 0
  | [], _ => rfl
  | v :: V, i => by
    show v * nth0 [] i + dotN V [] (i + 1) = 0
    rw [dotN_nil V (i + 1)]
    show v * 0 + 0 = 0
    lib_int

theorem dotN_shift (b : Int) (g : List Int) : ∀ (V : List Int) (i : Nat), dotN V (b :: g) (i + 1) = dotN V g i
  | [], _ => rfl
  | v :: V, i => by
    show v * nth0 g i + dotN V (b :: g) (i + 1 + 1) = v * nth0 g i + dotN V g (i + 1)
    rw [dotN_shift b g V (i + 1)]

theorem dot_dotN : ∀ (V g : List Int), dot V g = dotN V g 0
  | [], _ => rfl
  | v :: V, [] => by
    show (0 : Int) = v * 0 + dotN V [] (0 + 1)
    rw [dotN_nil]
    lib_int
  | v :: V, b :: g => by
    show v * b + dot V g = v * b + dotN V (b :: g) (0 + 1)
    rw [dotN_shift, dot_dotN V g]

theorem dotN_congr : ∀ (V g g' : List Int) (i : Nat), Agree V.length g g' i → dotN V g i = dotN V g' i
  | [], _, _, _, _ => rfl
  | v :: V, g, g', i, h => by
    have h' : nth0 g i = nth0 g' i ∧ Agree V.length g g' (i + 1) := h
    show v * nth0 g i + dotN V g (i + 1) = v * nth0 g' i + dotN V g' (i + 1)
    rw [h'.1, dotN_congr V g g' (i + 1) h'.2]

theorem len_map (f : List Int → Int) : ∀ Ws : List (List Int), (Ws.map f).length = Ws.length
  | [] => rfl
  | _ :: Ws => congrArg (· + 1) (len_map f Ws)

theorem lcomb_scl : ∀ (ds ks : List Int) (Ws : List (List Int)) (j : Nat),
    nth0 (lcomb (mulL ds ks) Ws) j = nth0 (lcomb ks (scl ds Ws)) j
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | d :: ds, k :: ks, w :: Ws, j => by
    show nth0 (vadd (vsc (d * k) w) (lcomb (mulL ds ks) Ws)) j = nth0 (vadd (vsc k (vsc d w)) (lcomb ks (scl ds Ws))) j
    rw [nth0_vadd, nth0_vadd, nth0_vsc, nth0_vsc, nth0_vsc, lcomb_scl ds ks Ws j]
    lib_int

theorem lcomb_map (M : List (List Int)) : ∀ (ks : List Int) (Bs : List (List Int)) (j : Nat),
    nth0 (lcomb ks (Bs.map (fun B => lcomb B M))) j = nth0 (lcomb (lcomb ks Bs) M) j
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, B :: Bs, j => by
    show nth0 (vadd (vsc k (lcomb B M)) (lcomb ks (Bs.map (fun B => lcomb B M)))) j
      = nth0 (lcomb (vadd (vsc k B) (lcomb ks Bs)) M) j
    rw [nth0_vadd, nth0_vsc, nth0_lcomb_vadd, nth0_lcomb_vsc, lcomb_map M ks Bs j]

/-- **kernel**: if x ≡ Σ_i g_i W_i modulo the rows (hrep), g_i = d_i k_i (hag) and d_i W_i = Σ_k B_ik r_k (hB),
    then x = Σ_k ((Σ_c x_c a_ck) + Σ_i k_i B_ik) r_k coordinatewise. -/
theorem kernel (M Ws As G Bs : List (List Int)) (ds ks x : List Int) (X : Nat → Int)
    (hrep : ∀ j, nth0 (lcomb (lcomb x As) M) j + nth0 (lcomb (lcomb x G) Ws) j = X j)
    (hag : Agree Ws.length (lcomb x G) (mulL ds ks) 0)
    (hB : Bs.map (fun B => lcomb B M) = scl ds Ws) (j : Nat) :
    nth0 (lcomb (vadd (lcomb x As) (lcomb ks Bs)) M) j = X j := by
  have hag' : Agree (Ws.map (fun w => nth0 w j)).length (lcomb x G) (mulL ds ks) 0 := by
    rw [len_map]
    exact hag
  have e : nth0 (lcomb (lcomb x G) Ws) j = nth0 (lcomb (lcomb ks Bs) M) j := by
    rw [nth0_lcomb, dot_comm, dot_dotN, dotN_congr _ _ _ 0 hag', ← dot_dotN, dot_comm, ← nth0_lcomb, lcomb_scl, ← hB,
      lcomb_map]
  rw [nth0_lcomb_vadd, ← e]
  exact hrep j

end ColCert8

#print axioms ColCert8.RepC
#print axioms ColCert8.repB
#print axioms ColCert8.nth0_vadd
#print axioms ColCert8.nth0_vsc
#print axioms ColCert8.nth0_lcomb
#print axioms ColCert8.dot_comm
#print axioms ColCert8.nth0_lcomb_vadd
#print axioms ColCert8.nth0_lcomb_vsc
#print axioms ColCert8.nth0_idN
#print axioms ColCert8.rep
#print axioms ColCert8.lcomb_col
#print axioms ColCert8.repC_of
#print axioms ColCert8.dotN_nil
#print axioms ColCert8.dotN_shift
#print axioms ColCert8.dot_dotN
#print axioms ColCert8.dotN_congr
#print axioms ColCert8.len_map
#print axioms ColCert8.lcomb_scl
#print axioms ColCert8.lcomb_map
#print axioms ColCert8.kernel
