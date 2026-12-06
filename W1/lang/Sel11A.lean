/-
  lang/Sel11A — T51 (11a weight-one factor, counting): **the residue identity behind the mod 6 selection**:
    sel N d = Σ_(c ∈ zl N) δ(d, 6c + 1),  t3 N d = Σ_(c ∈ zl N) δ(d, 3c),  sg d = (−1)^|d|,
    pt6:  2(sel d + sel(−d)) = (1 − t3 d)(1 − sg d)   (when the hit indices lie in the boxes),
  by d = r + 6q (ColCert10.ediv), six residues; no6L/no3L: 6x, 3x miss the small positive residues.
    sel, t3, no6L, no3L, no6', no3', sel_hit, sel_miss, t3_hit, t3_miss, sg6, pt6
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import W1.lang.Inv11
import W1.lang.All27wI
import W1.lang.Inner27w
import W1.lib.IntRing
import W1.lib.Semi

namespace Sel11A

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg)

abbrev Z := LibInt.intR

def sel (N : Nat) (d : Int) : Int := sumK Z (fun c => delta Z d (6 * c + 1)) (zl N)
def t3 (N : Nat) (d : Int) : Int := sumK Z (fun c => delta Z d (3 * c)) (zl N)

theorem no6L (Y : Int) (c : Nat) (hc1 : 1 ≤ c) (hc5 : c ≤ 5) (h : 6 * Y = Int.ofNat c) : False := by
  cases Y with
  | ofNat n =>
    have e : 6 * n = c := Int.ofNat.inj h
    cases n with
    | zero =>
      rw [← e] at hc1
      exact Nat.not_succ_le_zero 0 hc1
    | succ n =>
      rw [← e, show 6 * (n + 1) = 6 * n + 6 by lib_nat] at hc5
      exact Nat.not_succ_le_self 5 (Nat.le_trans (Nat.le_add_left 6 (6 * n)) hc5)
  | negSucc n => exact Int.noConfusion (show Int.negSucc (6 * n + 5) = Int.ofNat c from h)

theorem no3L (Y : Int) (c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (h : 3 * Y = Int.ofNat c) : False := by
  cases Y with
  | ofNat n =>
    have e : 3 * n = c := Int.ofNat.inj h
    cases n with
    | zero =>
      rw [← e] at hc1
      exact Nat.not_succ_le_zero 0 hc1
    | succ n =>
      rw [← e, show 3 * (n + 1) = 3 * n + 3 by lib_nat] at hc2
      exact Nat.not_succ_le_self 2 (Nat.le_trans (Nat.le_add_left 3 (3 * n)) hc2)
  | negSucc n => exact Int.noConfusion (show Int.negSucc (3 * n + 2) = Int.ofNat c from h)

theorem no6' (x y a b : Int) (e : Nat) (h1 : 1 ≤ e) (h5 : e ≤ 5) (he : a - b = Int.ofNat e) (h : 6 * x + a = 6 * y + b) : False :=
  no6L (y - x) e h1 h5 (by
    calc 6 * (y - x) = (6 * y + b) - (6 * x + a) + (a - b) := by lib_int
      _ = (6 * x + a) - (6 * x + a) + (a - b) := by rw [h]
      _ = a - b := by lib_int
      _ = Int.ofNat e := he)

theorem no3' (x y a b : Int) (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ 2) (he : a - b = Int.ofNat e) (h : 3 * x + a = 3 * y + b) : False :=
  no3L (y - x) e h1 h2 (by
    calc 3 * (y - x) = (3 * y + b) - (3 * x + a) + (a - b) := by lib_int
      _ = (3 * x + a) - (3 * x + a) + (a - b) := by rw [h]
      _ = a - b := by lib_int
      _ = Int.ofNat e := he)

theorem sel_hit (N : Nat) (d q : Int) (hd : d = 6 * q + 1) (hq : Int.natAbs q ≤ N) : sel N d = Z.one := by
  unfold sel
  rw [sumK_ext Z _ (fun c => delta Z c q) (fun c => by
    unfold delta
    by_cases h : c = q
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [hd, h])]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by
        have e6 : 6 * (c - q) = 0 := by
          calc 6 * (c - q) = (6 * c + 1) - (6 * q + 1) := by lib_int
            _ = 0 := by rw [← hd, ← e]; lib_int
        have e3 : 3 * (c - q) = 0 := All27w.two_cancel _ (by
          calc 2 * (3 * (c - q)) = 6 * (c - q) := by lib_int
            _ = 0 := e6)
        calc c = (c - q) + q := by lib_int
          _ = q := by rw [All27w.three_zero _ e3]; lib_int))])]
  exact count_zl Z q N hq

theorem sel_miss (N : Nat) (d : Int) (h : ∀ c, d = 6 * c + 1 → False) : sel N d = Z.zero :=
  Inv11.zsum _ (fun c => ite_neg' _ _ (h c)) _

theorem t3_hit (N : Nat) (d q : Int) (hd : d = 3 * q) (hq : Int.natAbs q ≤ N) : t3 N d = Z.one := by
  unfold t3
  rw [sumK_ext Z _ (fun c => delta Z c q) (fun c => by
    unfold delta
    by_cases h : c = q
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [hd, h])]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by
        have e3 : 3 * (c - q) = 0 := by
          calc 3 * (c - q) = 3 * c - 3 * q := by lib_int
            _ = 0 := by rw [← hd, ← e]; lib_int
        calc c = (c - q) + q := by lib_int
          _ = q := by rw [All27w.three_zero _ e3]; lib_int))])]
  exact count_zl Z q N hq

theorem t3_miss (N : Nat) (d : Int) (h : ∀ c, d = 3 * c → False) : t3 N d = Z.zero :=
  Inv11.zsum _ (fun c => ite_neg' _ _ (h c)) _

theorem sg6 (q : Int) (r : Int) : sg (6 * q + r) = sg r := by
  rw [show 6 * q + r = r + 2 * (3 * q) by lib_int]
  exact All27w.sg_even r (3 * q)

/-- **the residue identity.** -/
theorem pt6 (d : Int) (Ns Nt : Nat)
    (hs1 : ∀ q, d = 6 * q + 1 → Int.natAbs q ≤ Ns)
    (hs5 : ∀ q, -d = 6 * q + 1 → Int.natAbs q ≤ Ns)
    (ht : ∀ c, d = 3 * c → Int.natAbs c ≤ Nt) :
    2 * (sel Ns d + sel Ns (-d)) = (1 - t3 Nt d) * (1 - sg d) := by
  obtain ⟨q, r, t, hrt, hq⟩ := ColCert10.ediv 5 d
  match r, hrt, hq with
  | 0, _, hq =>
    have hd : d = 6 * q + 0 := by rw [hq]; show (0 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q) + 0 := by rw [hd]; lib_int
    rw [sel_miss Ns d (fun c hc => no6' c q 1 0 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl) rfl (hc.symm.trans hd)),
      sel_miss Ns (-d) (fun c hc => no6' c (-q) 1 0 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl) rfl (hc.symm.trans hn)),
      t3_hit Nt d (2 * q) (by rw [hd]; lib_int) (ht _ (by rw [hd]; lib_int)), hd, sg6]
    all_goals rfl
  | 1, _, hq =>
    have hd : d = 6 * q + 1 := by rw [hq]; show (1 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q) + (-1) := by rw [hd]; lib_int
    have h3 : d = 3 * (2 * q) + 1 := by rw [hd]; lib_int
    rw [sel_hit Ns d q hd (hs1 q hd),
      sel_miss Ns (-d) (fun c hc => no6' c (-q) 1 (-1) 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hc.symm.trans hn)),
      t3_miss Nt d (fun c hc => no3' (2 * q) c 1 0 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl) rfl (h3.symm.trans (hc.trans (by lib_int)))), hd, sg6]
    all_goals rfl
  | 2, _, hq =>
    have hd : d = 6 * q + 2 := by rw [hq]; show (2 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q) + (-2) := by rw [hd]; lib_int
    have h3 : d = 3 * (2 * q) + 2 := by rw [hd]; lib_int
    rw [sel_miss Ns d (fun c hc => no6' q c 2 1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl) rfl (hd.symm.trans hc)),
      sel_miss Ns (-d) (fun c hc => no6' c (-q) 1 (-2) 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hc.symm.trans hn)),
      t3_miss Nt d (fun c hc => no3' (2 * q) c 2 0 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 2) rfl (h3.symm.trans (hc.trans (by lib_int)))), hd, sg6]
    all_goals rfl
  | 3, _, hq =>
    have hd : d = 6 * q + 3 := by rw [hq]; show (3 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q) + (-3) := by rw [hd]; lib_int
    rw [sel_miss Ns d (fun c hc => no6' q c 3 1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hd.symm.trans hc)),
      sel_miss Ns (-d) (fun c hc => no6' c (-q) 1 (-3) 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hc.symm.trans hn)),
      t3_hit Nt d (2 * q + 1) (by rw [hd]; lib_int) (ht _ (by rw [hd]; lib_int)), hd, sg6]
    all_goals rfl
  | 4, _, hq =>
    have hd : d = 6 * q + 4 := by rw [hq]; show (4 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q) + (-4) := by rw [hd]; lib_int
    have h3 : d = 3 * (2 * q + 1) + 1 := by rw [hd]; lib_int
    rw [sel_miss Ns d (fun c hc => no6' q c 4 1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hd.symm.trans hc)),
      sel_miss Ns (-d) (fun c hc => no6' c (-q) 1 (-4) 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 5) rfl (hc.symm.trans hn)),
      t3_miss Nt d (fun c hc => no3' (2 * q + 1) c 1 0 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl) rfl (h3.symm.trans (hc.trans (by lib_int)))), hd, sg6]
    all_goals rfl
  | 5, _, hq =>
    have hd : d = 6 * q + 5 := by rw [hq]; show (5 : Int) + 6 * q = _; lib_int
    have hn : -d = 6 * (-q - 1) + 1 := by rw [hd]; lib_int
    have h3 : d = 3 * (2 * q + 1) + 2 := by rw [hd]; lib_int
    rw [sel_miss Ns d (fun c hc => no6' q c 5 1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl (hd.symm.trans hc)),
      sel_hit Ns (-d) (-q - 1) hn (hs5 _ hn),
      t3_miss Nt d (fun c hc => no3' (2 * q + 1) c 2 0 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 2) rfl (h3.symm.trans (hc.trans (by lib_int)))), hd, sg6]
    all_goals rfl
  | r + 6, hrt, _ =>
    exfalso
    have h2 : r + t + 1 = 0 := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      ((show r + t + 1 + 1 + 1 + 1 + 1 + 1 = r + 6 + t by lib_nat).trans hrt)))))
    nomatch h2

end Sel11A

#print axioms Sel11A.sel
#print axioms Sel11A.t3
#print axioms Sel11A.no6L
#print axioms Sel11A.no3L
#print axioms Sel11A.no6'
#print axioms Sel11A.no3'
#print axioms Sel11A.sel_hit
#print axioms Sel11A.sel_miss
#print axioms Sel11A.t3_hit
#print axioms Sel11A.t3_miss
#print axioms Sel11A.sg6
#print axioms Sel11A.pt6
