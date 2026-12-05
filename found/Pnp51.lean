/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 51. found/Pnp51 -- push and pop leave the other registers alone (CL3c, 9).

  The sweeps of a push or pop write every cell back; only one step writes. So the whole
  instruction changes the tape exactly as that one step does. Proved, for any machine M:
    * push_tape: after the push of Pnp49 (2 |xs| + 1 steps) the tape agrees on all tracks
      with tapeN of the start tape at the end cell pos + 1 + |xs| in state q;
    * pop_tape: after the pop of Pnp50 the tape agrees on all tracks with tapeN of the
      start tape at the cell pos + 1 + |ys| in state q1;
    * lay_other: a register on tracks a', v' is kept by tapeN at a cell where the writing
      leaves the bits a', v' of the symbol as they were;
    * push_other / pop_other: hence a register on other tracks is kept by a whole push or
      pop instruction, when the one writing step leaves its two bits alone.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp50

namespace Found.Pnp51

open Found.Pnp7 (nthd)
open Found.Pnp12 (sel selN)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47
open Found.Pnp48
open Found.Pnp49

/-- tapeN keeps a track at every cell when the write keeps that bit of the symbol. -/
theorem tapeN_track (M : TMk) (t : Tape) (c : Nat) (q : List Bool) (i : Nat) (hi : i < M.k + 1)
    (hw : nthd (M.write q (symAt M t c)) i = nthd (symAt M t c) i) :
    forall j, tapeN M t c q j i = t j i := by
  intro j
  show sel (Nat.beq j c) (nthd (M.write q (symAt M t c)) i) (t j i) = t j i
  cases e : Nat.beq j c with
  | false => rfl
  | true =>
    have ej : j = c := Found.Pnp2.beq_eq j c e
    rw [ej]
    show nthd (M.write q (symAt M t c)) i = t c i
    rw [hw]
    exact nthd_sym M t c i hi

theorem lay_other (M : TMk) (t : Tape) (c : Nat) (q : List Bool) (a v p : Nat) (zs : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t a v p zs)
    (hwa : nthd (M.write q (symAt M t c)) a = nthd (symAt M t c) a)
    (hwv : nthd (M.write q (symAt M t c)) v = nthd (symAt M t c) v) :
    Lay (tapeN M t c q) a v p zs :=
  lay_ext t (tapeN M t c q) a v (tapeN_track M t c q a ha hwa) (tapeN_track M t c q v hv hwv) zs p hl

theorem push_tape (M : TMk) (t0 : Tape) (a v pos : Nat) (q r : List Bool) (xs : List Bool)
    (ha : a < M.k + 1) (hl : Lay t0 a v (pos + 1) xs) (b : Bool) (hv : v < M.k + 1)
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) a = true)
    (hwv : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) v = b)
    (hrt : M.right q (symAt M t0 (pos + 1 + xs.length)) = false)
    (hnx : M.next q (symAt M t0 (pos + 1 + xs.length)) = r)
    (hkr : forall s, nthd s a = true -> Keep M r s false) :
    TEq M (tmRun M (xs.length + 1 + xs.length) (TCk.mk t0 (pos + 1) q)).tape
      (tapeN M t0 (pos + 1 + xs.length) q) := by
  have hl1 := push_lay M t0 a v (pos + 1) q b xs ha hv hl hkeep hwa hwv
  have hk : forall d, d < xs.length -> Keep M q (symAt M t0 (pos + 1 + d)) true := by
    intro d hd
    apply hkeep
    rw [nthd_sym M t0 (pos + 1 + d) a ha]
    exact lay_present t0 a v xs (pos + 1) hl d hd
  have hc := sweep_step M t0 (pos + 1) xs.length q hk
  have hpos : (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).pos = pos + xs.length := by
    rw [hc.2.1]
    show selN (M.right q (symAt M t0 (pos + 1 + xs.length))) _ _ = pos + xs.length
    rw [hrt]
    show pos + 1 + xs.length - 1 = pos + xs.length
    rw [Nat.add_right_comm pos 1 xs.length]
    rfl
  have hq : (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).q = r := by
    rw [hc.2.2]; exact hnx
  have hd1 : CEq M (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q))
      (TCk.mk (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + xs.length) r) :=
    And.intro (fun _ _ _ => rfl) (And.intro hpos hq)
  have hp : forall d, d < xs.length ->
      (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + 1 + d) a = true := by
    intro d hd
    have hd' : d < (xs ++ [b]).length := by
      rw [len_snoc b xs]; exact Nat.lt_succ_of_lt hd
    exact lay_present _ a v (xs ++ [b]) (pos + 1) hl1 d hd'
  have h2 := ret M (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape a pos xs.length r ha hp hkr
  have h3 := ceq_trans M _ _ _ (run_ext M _ _ hd1 xs.length) h2
  rw [(run_add M (xs.length + 1) (TCk.mk t0 (pos + 1) q) xs.length).symm]
  exact teq_trans M _ _ _ h3.1 hc.1

theorem pop_tape (M : TMk) (t0 : Tape) (a v pos : Nat) (q q1 : List Bool) (b : Bool) (ys : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v (pos + 1) (ys ++ [b]))
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (pos + 1 + (ys ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (pos + 1 + ys.length))) a = false)
    (hrt : M.right q1 (symAt M t0 (pos + 1 + ys.length)) = false)
    (hkr : forall s, nthd s a = true -> Keep M (M.next q1 (symAt M t0 (pos + 1 + ys.length))) s false) :
    TEq M (tmRun M ((ys ++ [b]).length + 1 + 1 + ys.length) (TCk.mk t0 (pos + 1) q)).tape
      (tapeN M t0 (pos + 1 + ys.length) q1) := by
  have h := pop_lay M t0 a v (pos + 1) q q1 b ys ha hv hl hkeep hturn herase
  have hk : forall d, d < (ys ++ [b]).length -> Keep M q (symAt M t0 (pos + 1 + d)) true := by
    intro d hd
    apply hkeep
    rw [nthd_sym M t0 (pos + 1 + d) a ha]
    exact lay_present t0 a v (ys ++ [b]) (pos + 1) hl d hd
  have h1 := sweep_step M t0 (pos + 1) (ys ++ [b]).length q hk
  have h2 : CEq M (tmStep M (TCk.mk t0 (pos + 1 + (ys ++ [b]).length) q)) (TCk.mk t0 (pos + 1 + ys.length) q1) := by
    refine And.intro ?_ (And.intro ?_ ?_)
    · exact tapeN_keep M t0 (pos + 1 + (ys ++ [b]).length) q hturn.wr
    · show selN (M.right q (symAt M t0 (pos + 1 + (ys ++ [b]).length))) _ _ = pos + 1 + ys.length
      rw [hturn.rt]
      show pos + 1 + (ys ++ [b]).length - 1 = pos + 1 + ys.length
      rw [len_snoc b ys]
      rfl
    · exact hturn.nx
  have h3 := step_ext M _ _ (ceq_trans M _ _ _ h1 h2)
  have hpos : (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).pos = pos + ys.length := by
    rw [h.2.1, hrt]
    show pos + 1 + ys.length - 1 = pos + ys.length
    rw [Nat.add_right_comm pos 1 ys.length]
    rfl
  have hd1 : CEq M (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q))
      (TCk.mk (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + ys.length)
        (M.next q1 (symAt M t0 (pos + 1 + ys.length)))) :=
    And.intro (fun _ _ _ => rfl) (And.intro hpos h.2.2.1)
  have hp : forall d, d < ys.length ->
      (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + 1 + d) a = true :=
    fun d hd => lay_present _ a v ys (pos + 1) h.1 d hd
  have h4 := ret M _ a pos ys.length _ ha hp hkr
  have h5 := ceq_trans M _ _ _ (run_ext M _ _ hd1 ys.length) h4
  rw [(run_add M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q) ys.length).symm]
  exact teq_trans M _ _ _ h5.1 h3.1

theorem push_other (M : TMk) (t0 : Tape) (a v pos : Nat) (q r : List Bool) (xs : List Bool)
    (ha : a < M.k + 1) (hl : Lay t0 a v (pos + 1) xs) (b : Bool) (hv : v < M.k + 1)
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) a = true)
    (hwv : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) v = b)
    (hrt : M.right q (symAt M t0 (pos + 1 + xs.length)) = false)
    (hnx : M.next q (symAt M t0 (pos + 1 + xs.length)) = r)
    (hkr : forall s, nthd s a = true -> Keep M r s false)
    (a' v' p' : Nat) (zs : List Bool) (ha' : a' < M.k + 1) (hv' : v' < M.k + 1) (hz : Lay t0 a' v' p' zs)
    (hwa' : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) a' = nthd (symAt M t0 (pos + 1 + xs.length)) a')
    (hwv' : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) v' = nthd (symAt M t0 (pos + 1 + xs.length)) v') :
    Lay (tmRun M (xs.length + 1 + xs.length) (TCk.mk t0 (pos + 1) q)).tape a' v' p' zs :=
  lay_teq M _ _ a' v' (push_tape M t0 a v pos q r xs ha hl b hv hkeep hwa hwv hrt hnx hkr) ha' hv' zs p'
    (lay_other M t0 _ q a' v' p' zs ha' hv' hz hwa' hwv')

theorem pop_other (M : TMk) (t0 : Tape) (a v pos : Nat) (q q1 : List Bool) (b : Bool) (ys : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v (pos + 1) (ys ++ [b]))
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (pos + 1 + (ys ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (pos + 1 + ys.length))) a = false)
    (hrt : M.right q1 (symAt M t0 (pos + 1 + ys.length)) = false)
    (hkr : forall s, nthd s a = true -> Keep M (M.next q1 (symAt M t0 (pos + 1 + ys.length))) s false)
    (a' v' p' : Nat) (zs : List Bool) (ha' : a' < M.k + 1) (hv' : v' < M.k + 1) (hz : Lay t0 a' v' p' zs)
    (hwa' : nthd (M.write q1 (symAt M t0 (pos + 1 + ys.length))) a' = nthd (symAt M t0 (pos + 1 + ys.length)) a')
    (hwv' : nthd (M.write q1 (symAt M t0 (pos + 1 + ys.length))) v' = nthd (symAt M t0 (pos + 1 + ys.length)) v') :
    Lay (tmRun M ((ys ++ [b]).length + 1 + 1 + ys.length) (TCk.mk t0 (pos + 1) q)).tape a' v' p' zs :=
  lay_teq M _ _ a' v' (pop_tape M t0 a v pos q q1 b ys ha hv hl hkeep hturn herase hrt hkr) ha' hv' zs p'
    (lay_other M t0 _ q1 a' v' p' zs ha' hv' hz hwa' hwv')

end Found.Pnp51

#print axioms Found.Pnp51.tapeN_track
#print axioms Found.Pnp51.lay_other
#print axioms Found.Pnp51.push_tape
#print axioms Found.Pnp51.pop_tape
#print axioms Found.Pnp51.push_other
#print axioms Found.Pnp51.pop_other
