/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 404. found/Owf404 -- the number of seeds with the same generator output (T332,
  Liu--Pass forward for general one-way functions, C2e (b5) 6).

  The generator output Gf f (x ++ r) starts with the seed part r (Owf379), so two seeds with the
  same output share r, and the seeds with the output of x ++ r are the x' with the same two
  hashes:
    * pre: the number of seeds of length N with the same output as w;
    * gf_split: Gf f (x' ++ r') = r' ++ Phi x' r';
    * pre_gen: pre (x ++ r) = #{x' : Phi x' r = Phi x r};
    * pre_at: for r = (h ++ z) ++ (gW ++ s2) as in Owf395.gf_smp,
        pre (x ++ r) = #{x' : rT K x' h = rT K x h and rT d (f x') s2 = rT d (f x) s2}.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf403

namespace Found.Owf404

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT len_rT)
open Found.Owf37 (tk dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI)
open Found.Owf123 (lgC)
open Found.Owf379 (Gf)

section
variable (f : List Bool -> List Bool) (n r1 : Nat)

def pre (N : Nat) (w : List Bool) : Nat := count (fun w' => beqL (Gf f w') (Gf f w)) (allBits N)

def Phi (x' r' : List Bool) : List Bool := dp r'.length (Gf f (x' ++ r'))

theorem gf_split (x' r' : List Bool) (hx' : x'.length = n)
    (hl : (x' ++ r').length = Nl kI n + (lgC n + r1)) (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Gf f (x' ++ r') = r' ++ Phi f x' r' := by
  have key : forall a b : List Bool, Gf f (x' ++ r') = a ++ b -> Gf f (x' ++ r') = a ++ dp a.length (Gf f (x' ++ r')) := by
    intro a b h
    rw [h, dp_app' _ a b rfl]
  have k := key (dp (nOf (Nl kI) (x' ++ r').length) (x' ++ r')) _ rfl
  rw [hl, hn, dp_app' n x' _ hx'] at k
  exact k

theorem pre_gen (R0 : Nat) (hR : n + R0 = Nl kI n + (lgC n + r1)) (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n)
    (x r : List Bool) (hx : x.length = n) (hr : r.length = R0) :
    pre f (n + R0) (x ++ r) = count (fun x' => beqL (Phi f x' r) (Phi f x r)) (allBits n) := by
  have hlen : forall x' r' : List Bool, x'.length = n -> r'.length = R0 -> (x' ++ r').length = Nl kI n + (lgC n + r1) := by
    intro x' r' h1 h2
    rw [Found.Owf140.lenB_app, h1, h2, hR]
  unfold pre
  rw [Found.Owf8.count_split R0 n, <- sumL_bv]
  refine sumL_congr_mem _ _ _ (fun x' hx' => ?_)
  have hx'l := allBits_len n x' hx'
  rw [Found.Owf3.count_ext_len R0 _ (fun r' => beqL (Phi f x' r') (Phi f x r) && beqL r' r) (fun r' hr' => ?_)]
  · exact Found.Owf340.point R0 (fun r' => beqL (Phi f x' r') (Phi f x r)) r hr
  · rw [gf_split f n r1 x' r' hx'l (hlen x' r' hx'l hr') hn, gf_split f n r1 x r hx (hlen x r hx hr) hn,
      Found.Owf41.beqL_app r' r _ _ (by rw [hr', hr])]
    cases beqL r' r <;> cases beqL (Phi f x' r') (Phi f x r) <;> rfl

theorem phi_at (K : Nat) (x' h z gW s2 : List Bool)
    (hx : x'.length = n) (hh : h.length = K * n) (hz : z.length = (n + 1 - K) * n) (hg : gW.length = lgC n)
    (hs2 : s2.length = r1) (hK : Found.Owf99.valB gW = K) (hKn : K <= n + 1) (hr1 : (n + 1) * (f x').length <= r1)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Phi f x' ((h ++ z) ++ (gW ++ s2)) = rT K x' h ++ rT (n + 1 - K) (f x') s2 := by
  unfold Phi
  rw [Found.Owf395.gf_smp f n r1 K x' h z gW s2 hx hh hz hg hs2 hK hKn hr1 hn, dp_app' _ _ _ rfl]

theorem pre_at (K L : Nat) (hlf : forall x, x.length = n -> (f x).length = L) (hr1 : (n + 1) * L <= r1)
    (x h z gW s2 : List Bool)
    (hx : x.length = n) (hh : h.length = K * n) (hz : z.length = (n + 1 - K) * n) (hg : gW.length = lgC n)
    (hs2 : s2.length = r1) (hK : Found.Owf99.valB gW = K) (hKn : K <= n + 1)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    pre f (n + ((n + 1) * n + (lgC n + r1))) (x ++ ((h ++ z) ++ (gW ++ s2))) =
      count (fun x' => beqL (rT K x' h) (rT K x h) && beqL (rT (n + 1 - K) (f x') s2) (rT (n + 1 - K) (f x) s2))
        (allBits n) := by
  have hR : (h ++ z) ++ (gW ++ s2) = (h ++ z) ++ (gW ++ s2) := rfl
  have hlr : ((h ++ z) ++ (gW ++ s2)).length = (n + 1) * n + (lgC n + r1) := by
    rw [Found.Owf140.lenB_app, Found.Owf140.lenB_app, Found.Owf140.lenB_app, hh, hz, hg, hs2,
      <- Found.Owf3.add_mul', Found.Owf379.sub_ok K (n + 1) hKn]
  rw [pre_gen f n r1 _ (Nat.add_assoc _ _ _).symm hn x _ hx hlr]
  have hrL : forall y, y.length = n -> (n + 1) * (f y).length <= r1 := by
    intro y hy; rw [hlf y hy]; exact hr1
  refine Found.Owf3.count_ext_len n _ _ (fun x' hx' => ?_)
  rw [phi_at f n r1 K x' h z gW s2 hx' hh hz hg hs2 hK hKn (hrL x' hx') hn,
    phi_at f n r1 K x h z gW s2 hx hh hz hg hs2 hK hKn (hrL x hx) hn]
  exact Found.Owf41.beqL_app _ _ _ _ (by
    rw [len_rT K x' h (by rw [hh, hx']), len_rT K x h (by rw [hh, hx])])

end

end Found.Owf404

#print axioms Found.Owf404.gf_split
#print axioms Found.Owf404.pre_gen
#print axioms Found.Owf404.phi_at
#print axioms Found.Owf404.pre_at
