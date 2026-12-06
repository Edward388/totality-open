/-
  lang/GroupRing — G1 (T43): the group ring K[C_p] of the cyclic group 𝔽_p = Zp m (p = m + 1) over any commutative ring K,
  as a commutative ring (no function extensionality: elements are length-p tuples).
    V, getN, tabN, getN_tabN, extN       tuples R × (R × … ()) with index access, tabulation and extensionality
    gt, tb, gt_tb, ext                    the same, indexed by Zp m
    gmul                                  (u ⋆ v)(c) = Σ_a u(a) v(c − a)
    gm_comm, gm_one, gm_dist, gm_assoc    the ring laws (reindexing a ↦ c − a and b ↦ b + a)
    gring                                 the commutative ring K[C_p]
  For K = 𝔽_q this is the ring in which the Gauss sum of lang/GaussSum satisfies g^q = (q/p) g (next step: quadratic reciprocity).

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.ConicSum

namespace GroupRing

open FTAChain ZMod YMChain FiniteRecChain DetChain

def V (R : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => R × V R n

section
variable {R : Type}

def getN (d : R) : (n : Nat) → V R n → Nat → R
  | 0, _, _ => d
  | _ + 1, u, 0 => u.1
  | n + 1, u, i + 1 => getN d n u.2 i

def tabN (f : Nat → R) : (n : Nat) → V R n
  | 0 => ()
  | n + 1 => (f 0, tabN (fun i => f (i + 1)) n)

theorem getN_tabN (d : R) : ∀ n (f : Nat → R) i, i < n → getN d n (tabN f n) i = f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, i + 1, h => getN_tabN d n (fun i => f (i + 1)) i (Nat.lt_of_succ_lt_succ h)

theorem extN (d : R) : ∀ n (u v : V R n), (∀ i, i < n → getN d n u i = getN d n v i) → u = v
  | 0, (), (), _ => rfl
  | n + 1, (a, u), (b, v), h => by
    have e0 : a = b := h 0 (Nat.zero_lt_succ n)
    have e1 : u = v := extN d n u v (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    rw [e0, e1]
end

variable {R : Type} (K : CRing R) (m : Nat)

def gt (u : V R (m + 1)) (x : Zp m) : R := getN K.zero (m + 1) u x.val

def tb (f : Zp m → R) : V R (m + 1) := tabN (fun i => f (mk m i)) (m + 1)

theorem gt_tb (f : Zp m → R) (x : Zp m) : gt K m (tb m f) x = f x := by
  show getN K.zero (m + 1) (tabN (fun i => f (mk m i)) (m + 1)) x.val = f x
  rw [getN_tabN K.zero (m + 1) _ x.val x.property, mk_val]

theorem ext (u v : V R (m + 1)) (h : ∀ x, gt K m u x = gt K m v x) : u = v :=
  extN K.zero (m + 1) u v (fun i hi => by
    have e : (mk m i).val = i := md_small m i hi
    have := h (mk m i)
    unfold gt at this
    rw [e] at this
    exact this)

def L : List (Zp m) := CMInert.allZ m (m + 1)

def gadd (u v : V R (m + 1)) : V R (m + 1) := tb m (fun x => K.add (gt K m u x) (gt K m v x))
def gneg (u : V R (m + 1)) : V R (m + 1) := tb m (fun x => K.neg (gt K m u x))
def gzero : V R (m + 1) := tb m (fun _ => K.zero)
def gone : V R (m + 1) := tb m (fun x => delta K x (ring m).zero)
def gmul (u v : V R (m + 1)) : V R (m + 1) :=
  tb m (fun c => sumK K (fun a => K.mul (gt K m u a) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m))

theorem gt_mul (u v : V R (m + 1)) (c : Zp m) :
    gt K m (gmul K m u v) c = sumK K (fun a => K.mul (gt K m u a) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m) :=
  gt_tb K m _ c

theorem shift (F : Zp m → R) (a : Zp m) : sumK K (fun b => F ((ring m).add b a)) (L m) = sumK K F (L m) :=
  reindex K _ (CMInert.complete_allZ m K) (fun b => (ring m).add b a) (fun b => (ring m).add b ((ring m).neg a))
    (fun x => by lib_ring) (fun y => by lib_ring) F

theorem flip (F : Zp m → R) (c : Zp m) : sumK K (fun a => F ((ring m).add c ((ring m).neg a))) (L m) = sumK K F (L m) :=
  reindex K _ (CMInert.complete_allZ m K) (fun a => (ring m).add c ((ring m).neg a)) (fun a => (ring m).add c ((ring m).neg a))
    (fun x => by lib_ring) (fun y => by lib_ring) F

theorem gm_comm (u v : V R (m + 1)) : gmul K m u v = gmul K m v u := ext K m _ _ (fun c => by
  rw [gt_mul, gt_mul]
  have e : sumK K (fun a => K.mul (gt K m u a) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m)
      = sumK K (fun a => (fun b => K.mul (gt K m v b) (gt K m u ((ring m).add c ((ring m).neg b)))) ((ring m).add c ((ring m).neg a))) (L m) :=
    sumK_ext K _ _ (fun a => by
      show _ = K.mul (gt K m v _) (gt K m u ((ring m).add c ((ring m).neg ((ring m).add c ((ring m).neg a)))))
      rw [show (ring m).add c ((ring m).neg ((ring m).add c ((ring m).neg a))) = a by lib_ring, K.mul_comm]) _
  rw [e]
  exact flip K m (fun b => K.mul (gt K m v b) (gt K m u ((ring m).add c ((ring m).neg b)))) c)

theorem gm_one (v : V R (m + 1)) : gmul K m (gone K m) v = v := ext K m _ _ (fun c => by
  rw [gt_mul]
  have e : sumK K (fun a => K.mul (gt K m (gone K m) a) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m)
      = sumK K (fun a => K.mul (delta K a (ring m).zero) (gt K m v ((ring m).add c ((ring m).neg a)))) (L m) :=
    sumK_ext K _ _ (fun a => by unfold gone; rw [gt_tb]) _
  rw [e]
  refine (pick K _ (CMInert.complete_allZ m K) (fun a => gt K m v ((ring m).add c ((ring m).neg a))) (ring m).zero).trans ?_
  show gt K m v ((ring m).add c ((ring m).neg (ring m).zero)) = _
  rw [show (ring m).add c ((ring m).neg (ring m).zero) = c by lib_ring])

theorem gm_dist (u v w : V R (m + 1)) : gmul K m u (gadd K m v w) = gadd K m (gmul K m u v) (gmul K m u w) := ext K m _ _ (fun c => by
  unfold gadd
  rw [gt_mul, gt_tb, gt_mul, gt_mul]
  rw [← sumK_add]
  exact sumK_ext K _ _ (fun a => by rw [gt_tb, K.distrib]) _)

theorem gm_assoc (u v w : V R (m + 1)) : gmul K m (gmul K m u v) w = gmul K m u (gmul K m v w) := ext K m _ _ (fun c => by
  rw [gt_mul, gt_mul]
  have e1 : sumK K (fun b => K.mul (gt K m (gmul K m u v) b) (gt K m w ((ring m).add c ((ring m).neg b)))) (L m)
      = sumK K (fun b => sumK K (fun a => K.mul (K.mul (gt K m u a) (gt K m v ((ring m).add b ((ring m).neg a)))) (gt K m w ((ring m).add c ((ring m).neg b)))) (L m)) (L m) :=
    sumK_ext K _ _ (fun b => by rw [gt_mul, sumK_mul]) _
  have e2 : sumK K (fun a => K.mul (gt K m u a) (gt K m (gmul K m v w) ((ring m).add c ((ring m).neg a)))) (L m)
      = sumK K (fun a => sumK K (fun b => K.mul (K.mul (gt K m u a) (gt K m v ((ring m).add b ((ring m).neg a)))) (gt K m w ((ring m).add c ((ring m).neg b)))) (L m)) (L m) :=
    sumK_ext K _ _ (fun a => by
      rw [gt_mul, mul_sumK]
      have e3 := shift K m (fun b => K.mul (K.mul (gt K m u a) (gt K m v ((ring m).add b ((ring m).neg a)))) (gt K m w ((ring m).add c ((ring m).neg b)))) a
      rw [← e3]
      exact sumK_ext K _ _ (fun b => by
        show _ = K.mul (K.mul (gt K m u a) (gt K m v ((ring m).add ((ring m).add b a) ((ring m).neg a)))) (gt K m w ((ring m).add c ((ring m).neg ((ring m).add b a))))
        rw [show (ring m).add ((ring m).add b a) ((ring m).neg a) = b by lib_ring,
          show (ring m).add c ((ring m).neg ((ring m).add b a)) = (ring m).add ((ring m).add c ((ring m).neg a)) ((ring m).neg b) by lib_ring,
          K.mul_assoc]) _) _
  rw [e1, e2, sumK_swap])

/-- **The group ring K[C_p] as a commutative ring.** -/
def gring : CRing (V R (m + 1)) where
  add := gadd K m
  mul := gmul K m
  neg := gneg K m
  zero := gzero K m
  one := gone K m
  add_assoc := fun a b c => ext K m _ _ (fun x => by unfold gadd; rw [gt_tb, gt_tb, gt_tb, gt_tb, K.add_assoc])
  add_comm := fun a b => ext K m _ _ (fun x => by unfold gadd; rw [gt_tb, gt_tb, K.add_comm])
  zero_add := fun a => ext K m _ _ (fun x => by unfold gadd gzero; rw [gt_tb, gt_tb, K.zero_add])
  add_neg := fun a => ext K m _ _ (fun x => by unfold gadd gneg gzero; rw [gt_tb, gt_tb, gt_tb, K.add_neg])
  mul_assoc := gm_assoc K m
  mul_comm := gm_comm K m
  one_mul := gm_one K m
  distrib := gm_dist K m

end GroupRing

#print axioms GroupRing.getN_tabN
#print axioms GroupRing.extN
#print axioms GroupRing.gt_tb
#print axioms GroupRing.ext
#print axioms GroupRing.gt_mul
#print axioms GroupRing.shift
#print axioms GroupRing.flip
#print axioms GroupRing.gm_comm
#print axioms GroupRing.gm_one
#print axioms GroupRing.gm_dist
#print axioms GroupRing.gm_assoc
#print axioms GroupRing.gring
