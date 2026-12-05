/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 184. found/Owf184 -- the Goldreich--Levin law holds in RMN for every f computed by
  a staged program (T332L, the Goldreich--Levin law, 17).

  For f with frun Fs (pe cf |z|) z = some (f z) for all z, GLLaw RMN (fun a u => enc u a) f
  holds: the decoder is the one-stage program glP IP IF (Owf178) with IP the predictor clocked at
  e (CompN) and IF the f-program behind the stripping stage clocked at cgOf cf; its fuel is the
  polynomial eAOf e (XE ...) (Owf183); its advice is enc (1^m) (enc (Sof a' n) (encT toks)) with
  a' the first pe e n + 1 bits of the predictor advice, m = pe (mEOf ...) n and toks the
  Goldreich--Levin stream (Owf168). Every query has length at most n, so the machine predictor
  bit is predX (Owf180.pb_link); the stream returns a candidate of length n that passes the test
  (Owf182.gl_streamE), and the test is f z = f x (Owf180.ok_link).
    * fx_len: |f x| <= n + pe cf n when f z = f x for some z of length n;
    * gl_law_n: the law.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf183

namespace Found.Owf184

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins revApp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL invOut count)
open Found.Owf2 (beqL_refl)
open Found.Owf14 (splits blk)
open Found.Owf24 (sel)
open Found.Owf25 (cand)
open Found.Owf27 (GLLaw predX glK)
open Found.Owf125 (frun frun_len stripP)
open Found.Owf127 (maxR)
open Found.Owf132 (CompN bndN)
open Found.Owf139 (bnd_ok)
open Found.Owf140 (enc_len)
open Found.Owf155 (RMN)
open Found.Owf168 (glStream)
open Found.Owf176 (encT)
open Found.Owf177 (pbM okM)
open Found.Owf178 (glP gp_res)
open Found.Owf179 (Sof)
open Found.Owf180 (pb_link ok_link)
open Found.Owf181 (AllIn)
open Found.Owf182 (mk_len glStream_in gl_streamE)
open Found.Owf183 (cgOf cLOf mEOf XE eAOf G2E SE TE sel_le sof_len toks_le glB_le eA_ge eA_e cnt_len)

theorem up {a b : Nat} (c : Nat) (h : a <= b) : a <= b + c := Nat.le_trans h (Nat.le_add_right _ _)

theorem fx_len (f : List Bool -> List Bool) (Fs : List (List Ins)) (cf : PE)
    (hFs : forall z, frun Fs (pe cf z.length) z = some (f z)) (n : Nat) (z x : List Bool)
    (hz : z.length = n) (h : f z = f x) : (f x).length <= n + pe cf n := by
  rw [<- h]
  have a := frun_len Fs (pe cf z.length) z (f z) (hFs z)
  rw [hz, Nat.add_comm] at a
  exact a

theorem in_len (B E u a : Nat) (hu : u <= B) (ha : a <= E + 1) : u + u + 2 + a <= 2 * B + (E + 3) := by
  have h : u + u + 2 + a <= B + B + 2 + (E + 1) := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hu hu) 2) ha
  have e : B + B + 2 + (E + 1) = 2 * B + (E + 3) := by lib_nat
  rw [e] at h
  exact h

theorem gl_law_n (f : List Bool -> List Bool) (Fs : List (List Ins)) (cf : PE)
    (hFs : forall z, frun Fs (pe cf z.length) z = some (f z)) :
    GLLaw RMN (fun a u => enc u a) f := by
  intro P e
  let IP := CompN (P.1 :: P.2) e
  let IF := CompN (stripP ++ Fs) (cgOf cf)
  let kP := (P.1 :: P.2).length
  let kF := (stripP ++ Fs).length
  let XP := XE e cf kP kF (maxR IP + 17) (maxR IF + 17)
  refine Exists.intro (glP IP IF, []) (Exists.intro (eAOf e XP) (And.intro (fun n => eA_e e XP n) ?_))
  intro n l advP seeds hl
  let a' := Found.Owf141.tk (pe e n + 1) advP
  let m := pe (mEOf e cf kP kF) n
  let toks := glStream (fun r => r) n l seeds
  let S := Sof a' n
  refine Exists.intro (enc (tr m) (enc S (encT toks))) ?_
  intro x hx
  have ha' : a'.length <= pe e n + 1 := Found.Owf143.tk_len _ _
  have ⟨k, hk⟩ := hx
  have ⟨g, hg⟩ := hk.2
  let P0 := predX RMN (fun a u => enc u a) f P e n advP x
  have hc0 : (cand n P0 l (blk (n * l) k.1 seeds) g).length = n := mk_len n _
  have hfx : (f x).length <= n + pe cf n := fx_len f Fs cf hFs n _ x hc0 hg.2
  -- the predictor bit
  have hpb : forall r, r.length <= n -> pbM IP m (revApp S []) (revApp (f x) []) r = P0 r := by
    intro r hr
    refine pb_link P e f n m advP x r (Nat.le_trans (bnd_ok kP e (cLOf e cf) n _ ?_) (Nat.le_add_right _ _))
    rw [enc_len, Found.Owf140.lenB_app]
    exact in_len (n + pe cf n + n) (pe e n) _ _ (Nat.add_le_add hfx hr) ha'
  -- the test
  have hok : forall z : List Bool, z.length <= n -> okM IF m (revApp S []) (revApp (f x) []) z = beqL (f z) (f x) := by
    intro z hz
    refine ok_link Fs cf (cgOf cf) f hFs n m a' (f x) z hz ?_ ?_ ?_
    · exact Nat.le_trans (Nat.le_add_right (pe cf n) (7 * n)) (Nat.le_add_right _ 3)
    · exact Nat.add_le_add_right (Nat.le_add_left _ _) 3
    · refine Nat.le_trans (bnd_ok kF (cgOf cf) (cLOf e cf) n _ ?_) (Nat.le_add_left _ _)
      rw [enc_len]
      exact in_len (n + pe cf n + n) (pe e n) _ _ (Nat.le_trans hz (Nat.le_add_left _ _)) ha'
  -- the stream returns a passing candidate
  have hex : Exists fun k : Nat × Nat => k ∈ splits ((1 + 1) * (n + 1)) /\ Exists fun g : List Bool =>
      InL g (allBits l) /\ okM IF m (revApp S []) (revApp (f x) []) (cand n P0 l (blk (n * l) k.1 seeds) g) = true := by
    refine Exists.intro k (And.intro hk.1 (Exists.intro g (And.intro hg.1 ?_)))
    rw [hok _ (Nat.le_of_eq hc0), hg.2]
    exact beqL_refl _
  have ⟨a, hres⟩ := gl_streamE (pbM IP m (revApp S []) (revApp (f x) [])) (okM IF m (revApp S []) (revApp (f x) []))
      (fun r => r) P0 n hpb l seeds [] hex
  -- sizes
  let X := pe XP n
  have hn : n <= X := up _ (up _ (up _ (up _ (up _ (up _ (Nat.le_add_right n _))))))
  have hsel : count (fun _ => true) (sel l) + 1 <= X := by
    refine up _ (up _ (up _ (up _ (up _ (up _ (Nat.le_trans ?_ (Nat.le_add_left _ n)))))))
    rw [cnt_len]
    exact Nat.add_le_add_right (Nat.le_trans (sel_le l) hl) 1
  have hS : S.length <= X := by
    refine up _ (up _ (up _ (up _ (up _ (Nat.le_trans ?_ (Nat.le_add_left _ _))))))
    show (Sof a' n).length <= 2 * (pe e n + 3) + 2 + n
    rw [sof_len]
    have e1 : 2 * (pe e n + 3) + 2 + n = 2 * (pe e n + 1) + 6 + n := by
      generalize pe e n = E
      lib_nat
    rw [e1]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha') 6) n
  have hF : (f x).length <= X := by
    refine up _ (up _ (up _ (up _ (Nat.le_trans ?_ (Nat.le_add_left _ _)))))
    show (f x).length <= pe cf n + n
    rw [Nat.add_comm (pe cf n) n]
    exact hfx
  have hm : m <= X := up _ (up _ (up _ (Nat.le_add_left _ _)))
  have hP : maxR IP + 17 <= X := up _ (up _ (Nat.le_add_left _ _))
  have hI : maxR IF + 17 <= X := up _ (Nat.le_add_left _ _)
  have ht : toks.length <= X := Nat.le_trans (toks_le e (fun r => r) n l seeds hl) (Nat.le_add_left _ _)
  have hA : AllIn X toks := glStream_in X (fun r => r) n l seeds (fun r hr => Nat.le_trans hr hn) hsel
  have hB := Nat.le_trans (glB_le IP IF m (f x) S toks X hF hm hS hP hI hA ht) (eA_ge e XP n)
  -- the run
  show invOut f x (frun [glP IP IF] (pe (eAOf e XP) n) (enc (f x) (enc (tr m) (enc S (encT toks))))) = true
  show invOut f x (Found.Owf124.pick (Found.Owf4.resRM (glP IP IF) (pe (eAOf e XP) n)
    (enc (f x) (enc (tr m) (enc S (encT toks))))) (frun [] (pe (eAOf e XP) n)) none) = true
  rw [gp_res IP IF m (f x) S toks _ hB]
  show beqL (f (Found.Owf168.interp (pbM IP m (revApp S []) (revApp (f x) [])) (okM IF m (revApp S []) (revApp (f x) []))
    toks [] [])) (f x) = true
  rw [hres.1, <- hok (cand n P0 l (blk (n * l) a.1.1 seeds) a.2) (Nat.le_of_eq (mk_len n _))]
  exact hres.2

end Found.Owf184

#print axioms Found.Owf184.fx_len
#print axioms Found.Owf184.in_len
#print axioms Found.Owf184.gl_law_n
