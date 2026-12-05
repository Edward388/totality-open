/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 392. found/Owf392 -- the value of the step distinguisher's input preparation
  (T332, Liu--Pass forward for general one-way functions, C2e (b4) 4).

  On y = 1^n 0 s fx hash rx r' [b'] with s = hc ++ (g ++ s2), |hc| = (n+1) n, |g| = L, the hash
  block padTo (n+1) (rT k x s) for k = valB g, and k + 1 <= mG <= n + 1, the map out of Owf391
  returns <fx, s2, zOf hc, JA k (i+1) x (aOf hc) (rx ++ ROf hc), rT k x (aOf hc) ++ (b' xor <s, r'>)
  :: (first i bits of U), W> with i = mG - (k+1):
    * val_valB; dp_ones; tkdp_len; bit_val; hash_tk;
    * isD_at: the input is in IsD; out_val: the value.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf391

namespace Found.Owf392

open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf2 (bv)
open Found.Owf7 (xb)
open Found.Owf19 (ip)
open Found.Owf20 (rT zs)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf58 (ones)
open Found.Owf81 (padTo)
open Found.Owf99 (valB)
open Found.Owf147 (tr_len)
open Found.Owf272 (pk)
open Found.Owf295 (val)
open Found.Owf374 (JA)
open Found.Owf388 (aOf ROf zOf)
open Found.Owf390 (JAT JA_eq tr_succ)
open Found.Owf391

theorem val_valB : forall g : List Bool, val g = valB g
  | [] => rfl
  | false :: q => by
    show val q + val q = 0 + 2 * valB q
    rw [val_valB q, Nat.zero_add, Nat.two_mul]
  | true :: q => by
    show val q + val q + 1 = 1 + 2 * valB q
    rw [val_valB q, Nat.two_mul, Nat.add_comm 1]

theorem dp_ones : forall (n : Nat) (u : List Bool), dp (n + 1) (ones n ++ false :: u) = u
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, u => dp_ones n u

theorem tkdp_len : forall (j t : Nat) (l : List Bool), l.length = j + t -> (tk j l).length = j /\ (dp j l).length = t
  | 0, t, [], h => And.intro rfl (h.trans (Nat.zero_add t))
  | 0, t, _ :: _, h => And.intro rfl (h.trans (Nat.zero_add t))
  | _ + 1, _, [], h => by
    rw [Nat.succ_add] at h
    exact Nat.noConfusion h
  | j + 1, t, _ :: l, h => by
    rw [Nat.succ_add] at h
    have ih := tkdp_len j t l (Nat.succ.inj h)
    exact And.intro (congrArg Nat.succ ih.1) ih.2

theorem bit_val (b' : Bool) (s r' : List Bool) (h : s.length = r'.length) :
    rT 1 (b' :: s) (true :: r') = [xb b' (ip s r')] := by
  rw [Found.Owf224.rt1_ip (b' :: s) (true :: r') (congrArg Nat.succ h)]
  cases b' <;> rfl

theorem hash_tk (n k : Nat) (x hc rest : List Bool) (hx : x.length = n) (hk : k <= n + 1)
    (ha : (aOf n k hc).length = k * n) :
    tk k (padTo (n + 1) (rT k x (hc ++ rest))) = rT k x (aOf n k hc) := by
  have hhc : hc = aOf n k hc ++ dp (k * n) hc := by
    unfold aOf
    exact (Found.Owf37.tk_dp (k * n) hc).symm
  have e1 : rT k x (hc ++ rest) = rT k x (aOf n k hc) :=
    (congrArg (fun h => rT k x (h ++ rest)) hhc).trans
      ((congrArg (rT k x) (Found.Owf13.app_assoc' _ _ _)).trans
        (Found.Owf77.rT_app k x (aOf n k hc) (dp (k * n) hc ++ rest) (by rw [ha, hx])))
  rw [e1]
  have hl : (rT k x (aOf n k hc)).length = k := Found.Owf20.len_rT k x _ (by rw [ha, hx])
  have ⟨d, hd⟩ : Exists fun d => k + d = n + 1 := Exists.intro _ (Found.Owf379.sub_ok k (n + 1) hk)
  rw [Found.Owf198.padTo_eq _ (n + 1) d (by rw [hl]; exact hd)]
  exact tk_app' k _ _ hl

section
variable (x hc g s2 fx rx r' U W : List Bool) (b' : Bool) (n Lf L r1 mG : Nat)

def sOf : List Bool := hc ++ (g ++ s2)
def yOf : List Bool :=
  ones n ++ false :: (sOf hc g s2 ++ (fx ++ (padTo (n + 1) (rT (valB g) x (sOf hc g s2)) ++ ((rx ++ r') ++ [b']))))
def zIn : List Bool :=
  dI (yOf x hc g s2 fx rx r' b' n) n ((n + 1) * n + (L + r1)) Lf ((n + 1) * n) L mG (pow2 L) U W

theorem len_s (hh : hc.length = (n + 1) * n) (hg : g.length = L) (hs : s2.length = r1) :
    (sOf hc g s2).length = (n + 1) * n + (L + r1) := by
  unfold sOf
  rw [Found.Owf140.lenB_app, Found.Owf140.lenB_app, hh, hg, hs]

theorem isD_at (hh : hc.length = (n + 1) * n) (hg : g.length = L) (hs : s2.length = r1)
    (hW : Found.Owf226.IsTupF 3 W) :
    IsD (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) /\ sS (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) = sOf hc g s2 /\
      gG (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) = g /\ sT (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) = s2 /\
      hC (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) = hc := by
  generalize hz : zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG = z
  have z0 : pk 0 z = yOf x hc g s2 fx rx r' b' n := by rw [<- hz]; exact e0 _ _ _ _ _ _ _ _ _ _
  have z1 : pk 1 z = tr n := by rw [<- hz]; exact e1 _ _ _ _ _ _ _ _ _ _
  have z2 : pk 2 z = tr ((n + 1) * n + (L + r1)) := by rw [<- hz]; exact e2 _ _ _ _ _ _ _ _ _ _
  have z4 : pk 4 z = tr ((n + 1) * n) := by rw [<- hz]; exact e4 _ _ _ _ _ _ _ _ _ _
  have z5 : pk 5 z = tr L := by rw [<- hz]; exact e5 _ _ _ _ _ _ _ _ _ _
  have hn1 : (n1 z).length = n + 1 := by unfold n1; rw [z1, tr_succ, tr_len]
  have hS : sS z = sOf hc g s2 := by
    unfold sS
    rw [hn1, z0, z2, tr_len]
    unfold yOf
    rw [dp_ones]
    exact tk_app' _ _ _ (len_s hc g s2 n L r1 hh hg hs)
  have hC' : hC z = hc := by
    unfold hC
    rw [hS, z4, tr_len]
    exact tk_app' _ _ _ hh
  have hR : sR z = g ++ s2 := by
    unfold sR
    rw [hS, z4, tr_len]
    exact dp_app' _ _ _ hh
  have hG : gG z = g := by
    unfold gG
    rw [hR, z5, tr_len]
    exact tk_app' _ _ _ hg
  have hT : sT z = s2 := by
    unfold sT
    rw [hR, z5, tr_len]
    exact dp_app' _ _ _ hg
  refine And.intro ?_ (And.intro hS (And.intro hG (And.intro hT hC')))
  refine Exists.intro _ (Exists.intro n (Exists.intro _ (Exists.intro Lf (Exists.intro _ (Exists.intro L
    (Exists.intro mG (Exists.intro U (Exists.intro W (And.intro hz.symm (And.intro ?_ hW))))))))))
  rw [hG, hg]

theorem out_val (hx : x.length = n) (hh : hc.length = (n + 1) * n) (hg : g.length = L) (hs : s2.length = r1)
    (hf : fx.length = Lf) (hrx : rx.length = n) (hr : r'.length = (n + 1) * n + (L + r1))
    (hk : valB g + 1 <= mG) (hm : mG <= n + 1) (hW : Found.Owf226.IsTupF 3 W) :
    out (zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG) =
      q6 fx s2 (zOf n (valB g) (mG - (valB g + 1)) hc)
        (JA (valB g) (mG - (valB g + 1) + 1) x (aOf n (valB g) hc) (rx ++ ROf n (valB g) (mG - (valB g + 1)) hc))
        (rT (valB g) x (aOf n (valB g) hc) ++ (xb b' (ip (sOf hc g s2) r') :: tk (mG - (valB g + 1)) U)) W := by
  have ⟨_, eS, hG, hT, hC'⟩ := isD_at x hc g s2 fx rx r' U W b' n Lf L r1 mG hh hg hs hW
  generalize hz : zIn x hc g s2 fx rx r' U W b' n Lf L r1 mG = z at eS hG hT hC'
  have z0 : pk 0 z = yOf x hc g s2 fx rx r' b' n := by rw [<- hz]; exact e0 _ _ _ _ _ _ _ _ _ _
  have z1 : pk 1 z = tr n := by rw [<- hz]; exact e1 _ _ _ _ _ _ _ _ _ _
  have z2 : pk 2 z = tr ((n + 1) * n + (L + r1)) := by rw [<- hz]; exact e2 _ _ _ _ _ _ _ _ _ _
  have z3 : pk 3 z = tr Lf := by rw [<- hz]; exact e3 _ _ _ _ _ _ _ _ _ _
  have z6 : pk 6 z = tr mG := by rw [<- hz]; exact e6 _ _ _ _ _ _ _ _ _ _
  have z8 : pk 8 z = U := by rw [<- hz]; exact e8 _ _ _ _ _ _ _ _ _ _
  have z9 : pk 9 z = W := by rw [<- hz]; exact e9 _ _ _ _ _ _ _ _ _ _
  have hsl := len_s hc g s2 n L r1 hh hg hs
  have hn1 : (n1 z).length = n + 1 := by unfold n1; rw [z1, tr_succ, tr_len]
  have hY0 : dp (n1 z).length (pk 0 z) = sOf hc g s2 ++ (fx ++ (padTo (n + 1) (rT (valB g) x (sOf hc g s2)) ++
      ((rx ++ r') ++ [b']))) := by
    rw [hn1, z0]
    exact dp_ones n _
  have hy1 : y1 z = fx ++ (padTo (n + 1) (rT (valB g) x (sOf hc g s2)) ++ ((rx ++ r') ++ [b'])) := by
    unfold y1; rw [hY0, z2, tr_len]; exact dp_app' _ _ _ hsl
  have hfX : fX z = fx := by unfold fX; rw [hy1, z3, tr_len]; exact tk_app' _ _ _ hf
  have hy2 : y2 z = padTo (n + 1) (rT (valB g) x (sOf hc g s2)) ++ ((rx ++ r') ++ [b']) := by
    unfold y2; rw [hy1, z3, tr_len]; exact dp_app' _ _ _ hf
  have hkn : valB g <= n + 1 := Nat.le_trans (Nat.le_succ _) (Nat.le_trans hk hm)
  have hpl : (padTo (n + 1) (rT (valB g) x (sOf hc g s2))).length = n + 1 :=
    Found.Owf81.len_padTo _ _ (Nat.le_trans (Found.Owf146.len_rT_le _ _ _) hkn)
  have hhS : hS z = padTo (n + 1) (rT (valB g) x (sOf hc g s2)) := by
    unfold hS; rw [hy2, hn1]; exact tk_app' _ _ _ hpl
  have hy3 : y3 z = rx ++ (r' ++ [b']) := by
    unfold y3; rw [hy2, hn1, dp_app' _ _ _ hpl]; exact Found.Owf13.app_assoc' _ _ _
  have hrX : rX z = rx := by unfold rX; rw [hy3, z1, tr_len]; exact tk_app' _ _ _ hrx
  have hy4 : y4 z = r' ++ [b'] := by unfold y4; rw [hy3, z1, tr_len]; exact dp_app' _ _ _ hrx
  have hrP : rP z = r' := by unfold rP; rw [hy4, z2, tr_len]; exact tk_app' _ _ _ hr
  have hbL : bL z = [b'] := by unfold bL; rw [hy4, z2, tr_len]; exact dp_app' _ _ _ hr
  have hkT : kT z = tr (valB g) := by unfold kT; rw [hG, val_valB]
  have hknT : knT z = tr (valB g * n) := by unfold knT; rw [hkT, z1, tr_len, tr_len]
  have hiT : iT z = tr (mG - (valB g + 1)) := by
    unfold iT; rw [hkT, tr_succ, tr_len, z6]; exact dp_tr (valB g + 1) mG
  have hinT : inT z = tr ((mG - (valB g + 1)) * n) := by unfold inT; rw [hiT, z1, tr_len, tr_len]
  have haA : aA z = aOf n (valB g) hc := by unfold aA; rw [hknT, tr_len, hC']; rfl
  have hq1 : q1 z = dp n (dp (valB g * n) hc) := by unfold q1; rw [z1, tr_len, hknT, tr_len, hC']
  have hrO : rO z = ROf n (valB g) (mG - (valB g + 1)) hc := by unfold rO; rw [hinT, tr_len, hq1]; rfl
  have hzO : zO z = zOf n (valB g) (mG - (valB g + 1)) hc := by unfold zO; rw [hinT, tr_len, hq1]; rfl
  have hki : valB g + 1 + (mG - (valB g + 1)) = mG := Found.Owf379.sub_ok (valB g + 1) mG hk
  have hdec := Found.Owf388.heq_ok n (valB g) (mG - (valB g + 1)) mG hki hm
  rw [hdec] at hh
  have ⟨la, ld⟩ := tkdp_len _ _ hc hh
  have ⟨_, ld2⟩ := tkdp_len _ _ _ ld
  have ⟨lR, _⟩ := tkdp_len _ _ _ ld2
  have hlR : (rx ++ ROf n (valB g) (mG - (valB g + 1)) hc).length = (mG - (valB g + 1) + 1) * x.length := by
    rw [Found.Owf140.lenB_app, hrx, hx, Nat.succ_mul, Nat.add_comm]
    unfold ROf
    rw [lR]
  have hpP : pP z = JA (valB g) (mG - (valB g + 1) + 1) x (aOf n (valB g) hc)
      (rx ++ ROf n (valB g) (mG - (valB g + 1)) hc) := by
    unfold pP
    rw [hkT, hiT, tr_succ, tr_len, tr_len, z1, tr_len, haA, hrX, hrO, JA_eq _ _ x _ _ hlR, hx]
  have hbit : bitL z = [xb b' (ip (sOf hc g s2) r')] := by
    unfold bitL
    rw [hbL, eS, hrP]
    exact bit_val b' _ _ (hsl.trans hr.symm)
  have hvV : vV z = rT (valB g) x (aOf n (valB g) hc) ++ (xb b' (ip (sOf hc g s2) r') :: tk (mG - (valB g + 1)) U) := by
    unfold vV
    rw [hkT, tr_len, hhS, hbit, hiT, tr_len, z8]
    unfold sOf
    rw [hash_tk n (valB g) x hc (g ++ s2) hx hkn la]
    rfl
  unfold out
  rw [hfX, hT, hzO, hpP, hvV, z9]
  try rfl
end

end Found.Owf392

#print axioms Found.Owf392.val_valB
#print axioms Found.Owf392.dp_ones
#print axioms Found.Owf392.tkdp_len
#print axioms Found.Owf392.bit_val
#print axioms Found.Owf392.hash_tk
#print axioms Found.Owf392.len_s
#print axioms Found.Owf392.isD_at
#print axioms Found.Owf392.out_val
