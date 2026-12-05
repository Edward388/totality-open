/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 128. found/Pnp128 -- transversal cliques that cover a correction set (proof
  complexity ladder, step 2: the positive side of the clique-colouring count).

  The n = k b vertices form k blocks of b. A sequence sigma in allSeq b k chooses the vertex
  l b + sigma l in block l; the positive test input xpos is the clique on the chosen vertices.
  For a correction set T of different off-diagonal edge variables, with end point set V (of
  size |V| = cntI V n), proved:
    * pos_clique: the chosen vertices form a k-clique of xpos (the hypothesis of Pnp112);
    * pos_cover: |T| <= |V|^2 and #{sigma : xpos sigma covers T} * b^|V| <= b^k (if two end
      points share a block nothing covers T; otherwise every block of an end point is forced);
    * pos_one: #{sigma : xpos sigma v = true} * b^2 <= b^k for an off-diagonal v.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp127

namespace Found.Pnp128

open Found.Pnp65 (bv selN cntI anyI anyI_true anyI_false var_inj or_true_r bv_le)
open Found.Pnp90 (allI)
open Found.Pnp95 (inj_count)
open Found.Pnp96 (anyI_ex)
open Found.Pnp115 (anyL anyL_true lsum lsum_le mem_cons_cases beq_eq beq_self and_true_l and_true_r)
open Found.Pnp116 (allL allL_mem anyL_ex)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp123 (Dist offE)
open Found.Pnp124 (allSeq allSeq_rng extF extF_at extF_lt good forced_count)
open Found.Pnp125 (inE srch srch_spec or_cases)
open Found.Pnp126 (edges_le_sq pigeon)
open Found.Pnp127 (decode srcV dstV edgesOf mem_mapL_inv allI_of split_lt)
open Found.Pnp104 (pv lin_lt)
open Found.Pnp112 (Clique)

def xpos (n b k : Nat) (sg : Nat -> Nat) (v : Nat) : Bool :=
  anyI (fun l => anyI (fun l' => Nat.beq v (pv n (l * b + sg l) (l' * b + sg l')) && !(Nat.beq l l')) k) k

theorem vtx_lt (b k l w : Nat) (hl : l < k) (hw : w < b) : l * b + w < k * b := lin_lt l w k b hl hw

theorem pos_clique (b k : Nat) (sg : Nat -> Nat) (hs : sg ∈ allSeq b k) :
    Clique (k * b) k (fun l => l * b + sg l) (xpos (k * b) b k sg) := by
  have rg := allSeq_rng b k sg hs
  refine Clique.mk (fun l hl => vtx_lt b k l _ hl (rg l hl)) (fun l l' hl hl' he => (var_inj b l l' _ _ (rg l hl) (rg l' hl') he).1)
    (fun l l' hll hl' => ?_)
  have hl : l < k := Nat.lt_trans hll hl'
  refine anyI_true _ l ?_ k hl
  refine anyI_true _ l' ?_ k hl'
  show (Nat.beq (pv (k * b) (l * b + sg l) (l' * b + sg l')) (pv (k * b) (l * b + sg l) (l' * b + sg l')) && !(Nat.beq l l')) = true
  rw [beq_self]
  cases e : Nat.beq l l' with
  | true => rw [beq_eq l l' e] at hll; exact absurd hll (Nat.lt_irrefl l')
  | false => rfl

/-- If xpos sigma has the edge p(i, j), both ends are chosen vertices. -/
theorem pos_ends (b k : Nat) (sg : Nat -> Nat) (i j : Nat) (_hi : i < k * b) (hj : j < k * b) (hs : sg ∈ allSeq b k)
    (h : xpos (k * b) b k sg (pv (k * b) i j) = true) :
    (Exists fun l => l < k /\ i = l * b + sg l) /\ (Exists fun l => l < k /\ j = l * b + sg l) := by
  have rg := allSeq_rng b k sg hs
  cases anyI_ex _ k h with
  | intro l hl =>
    cases anyI_ex _ k hl.2 with
    | intro l' hl' =>
      have inj := var_inj (k * b) i _ j _ hj (vtx_lt b k l' _ hl'.1 (rg l' hl'.1)) (beq_eq _ _ (and_true_l hl'.2))
      exact And.intro (Exists.intro l (And.intro hl.1 inj.1)) (Exists.intro l' (And.intro hl'.1 inj.2))

/-! Covering a correction set. -/

def tP (b : Nat) (V : Nat -> Bool) (l : Nat) (sg : Nat -> Nat) : Bool :=
  allI (fun w => !(V (l * b + w)) || Nat.beq (sg l) w) b

def forcedB (b : Nat) (V : Nat -> Bool) (l : Nat) : Bool := anyI (fun w => V (l * b + w)) b

def twoB (b k : Nat) (V : Nat -> Bool) : Bool :=
  anyI (fun l => anyI (fun w => anyI (fun w' => V (l * b + w) && V (l * b + w') && !(Nat.beq w w')) b) b) k

theorem pow_le_exp (b : Nat) (hb : 1 <= b) : forall (a c : Nat), a <= c -> b ^ a <= b ^ c
  | a, 0, h => by
    cases a with
    | zero => exact Nat.le_refl 1
    | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | a, c + 1, h => by
    cases Found.Pnp115.lt_succ_cases (Nat.lt_succ_of_le h) with
    | inl l =>
      have t := pow_le_exp b hb a c (Nat.le_of_lt_succ l)
      show b ^ a <= b ^ c * b
      exact Nat.le_trans t (Nat.le_trans (Nat.le_of_eq (Found.Pnp114.mul_one' _).symm) (Found.Pnp99.mul_le_l' hb _))
    | inr e => rw [e]; exact Nat.le_refl _

theorem allI_mem (g : Nat -> Bool) : forall k, allI g k = true -> forall p, p < k -> g p = true
  | 0, _, p, hp => absurd hp (Nat.not_lt_zero p)
  | k + 1, h, p, hp => by
    cases Found.Pnp115.lt_succ_cases hp with
    | inl l => exact allI_mem g k (and_true_l h) p l
    | inr e => rw [e]; exact and_true_r h

/-- The end point set V of T, and the covering count. -/
theorem pos_cover (b k : Nat) (hb : 1 <= b) (T : List Nat) (hT : forall v, v ∈ T -> offE (k * b) v = true) (hd : Dist T) :
    T.length <= cntI (inE (edgesOf (k * b) T)) (k * b) * cntI (inE (edgesOf (k * b) T)) (k * b) /\
    lsum (fun sg => bv (allL (xpos (k * b) b k sg) T)) (allSeq b k) * b ^ (cntI (inE (edgesOf (k * b) T)) (k * b)) <= b ^ k := by
  let n := k * b
  let E := edgesOf n T
  let V := inE E
  refine And.intro ?_ ?_
  · refine edges_le_sq n V T hd (fun v hv => ?_)
    have dv := decode n v (hT v hv)
    have hmem : (srcV n v, dstV n v) ∈ E := mem_mapL _ v T hv
    refine Exists.intro (srcV n v) (Exists.intro (dstV n v) (And.intro dv.1 (And.intro dv.2.1 (And.intro dv.2.2.1 (And.intro ?_ ?_)))))
    · refine anyL_true _ (srcV n v, dstV n v) ?_ E hmem
      show (Nat.beq (srcV n v) (srcV n v) || Nat.beq (srcV n v) (dstV n v)) = true
      rw [beq_self]; rfl
    · refine anyL_true _ (srcV n v, dstV n v) ?_ E hmem
      show (Nat.beq (dstV n v) (srcV n v) || Nat.beq (dstV n v) (dstV n v)) = true
      rw [beq_self]; exact or_true_r _
  · -- every end point of a covered T is a chosen vertex
    have chosen : forall sg, sg ∈ allSeq b k -> allL (xpos n b k sg) T = true -> forall u, V u = true ->
        Exists fun l => l < k /\ u = l * b + sg l := by
      intro sg hs hc u hu
      cases anyL_ex _ E hu with
      | intro e he =>
        cases mem_mapL_inv _ e T he.1 with
        | intro v hv =>
          have dv := decode n v (hT v hv.1)
          have xv := allL_mem _ T v hc hv.1
          rw [dv.2.2.1] at xv
          have ends := pos_ends b k sg _ _ dv.1 dv.2.1 hs xv
          have he2 := he.2
          rw [hv.2] at he2
          cases or_cases he2 with
          | inl q => rw [beq_eq _ _ q]; exact ends.1
          | inr q => rw [beq_eq _ _ q]; exact ends.2
    cases etw : twoB b k V with
    | true =>
      -- two end points in one block: nothing covers T
      have z : lsum (fun sg => bv (allL (xpos n b k sg) T)) (allSeq b k) = 0 := by
        refine Found.Pnp115.lsum_zero_of _ _ (fun sg hs => ?_)
        cases ec : allL (xpos n b k sg) T with
        | false => rfl
        | true =>
          have rg := allSeq_rng b k sg hs
          cases anyI_ex _ k etw with
          | intro l hl =>
            cases anyI_ex _ b hl.2 with
            | intro w hw =>
              cases anyI_ex _ b hw.2 with
              | intro w' hw' =>
                have h3 := hw'.2
                have c1 := chosen sg hs ec _ (and_true_l (and_true_l h3))
                have c2 := chosen sg hs ec _ (and_true_r (and_true_l h3))
                cases c1 with
                | intro l1 h1 =>
                  cases c2 with
                  | intro l2 h2 =>
                    have i1 := var_inj b l l1 w (sg l1) hw.1 (rg l1 h1.1) h1.2
                    have i2 := var_inj b l l2 w' (sg l2) hw'.1 (rg l2 h2.1) h2.2
                    have eww : w = w' := by rw [i1.2, i2.2, <- i1.1, <- i2.1]
                    have t := and_true_r h3
                    rw [eww, beq_self] at t
                    exact Bool.noConfusion t
      rw [z, Found.Pnp97.zero_mul']
      exact Nat.zero_le _
    | false =>
      have loc : forall p f f', (forall i, i <= p -> f i = f' i) -> tP b V p f = tP b V p f' := by
        intro p f f' hf
        show allI (fun w => !(V (p * b + w)) || Nat.beq (f p) w) b = allI (fun w => !(V (p * b + w)) || Nat.beq (f' p) w) b
        rw [hf p (Nat.le_refl p)]
      have uniq : forall p f, forcedB b V p = true -> forall v w, tP b V p (extF f p v) = true -> tP b V p (extF f p w) = true -> v = w := by
        intro p f hp v w hv hw
        cases anyI_ex _ b hp with
        | intro w0 hw0 =>
          have a1 := allI_mem _ b hv w0 hw0.1
          have a2 := allI_mem _ b hw w0 hw0.1
          have a1' : (!(V (p * b + w0)) || Nat.beq (extF f p v p) w0) = true := a1
          have a2' : (!(V (p * b + w0)) || Nat.beq (extF f p w p) w0) = true := a2
          rw [hw0.2, extF_at] at a1'
          rw [hw0.2, extF_at] at a2'
          exact (beq_eq _ _ a1').trans (beq_eq _ _ a2').symm
      have fc := forced_count b (tP b V) (forcedB b V) loc uniq k
      -- end points inject into forced blocks
      have hinj : cntI V n <= cntI (forcedB b V) k := by
        let blk : Nat -> Nat := fun u => srch (fun l => anyI (fun w => Nat.beq u (l * b + w)) b) k
        have dec : forall u, u < n -> Exists fun w => w < b /\ blk u < k /\ u = blk u * b + w := by
          intro u hu
          cases split_lt b k u hu with
          | intro l hl =>
            cases hl with
            | intro w hw =>
              have hrow : anyI (fun w' => Nat.beq u (l * b + w')) b = true := anyI_true _ w (by rw [hw.2.2]; exact beq_self _) b hw.2.1
              have sp := srch_spec (fun l => anyI (fun w => Nat.beq u (l * b + w)) b) k (anyI_true _ l hrow k hw.1)
              cases anyI_ex _ b sp.2 with
              | intro w' hw' => exact Exists.intro w' (And.intro hw'.1 (And.intro sp.1 (beq_eq _ _ hw'.2)))
        refine inj_count V blk k n (forcedB b V) (fun u hu hV => ?_) (fun u u' hu hu' hV hV' he => ?_)
        · cases dec u hu with
          | intro w hw =>
            refine And.intro hw.2.1 (anyI_true _ w ?_ b hw.1)
            rw [<- hw.2.2]; exact hV
        · cases dec u hu with
          | intro w hw =>
            cases dec u' hu' with
            | intro w' hw' =>
              have hu2 := hw.2.2
              have hu2' := hw'.2.2
              rw [he] at hu2
              cases Nat.decEq w w' with
              | isTrue q => exact hu2.trans (by rw [q]; exact hu2'.symm)
              | isFalse q =>
                have t : twoB b k V = true := by
                  refine anyI_true _ (blk u') ?_ k hw'.2.1
                  refine anyI_true _ w ?_ b hw.1
                  refine anyI_true _ w' ?_ b hw'.1
                  rw [<- hu2, <- hu2', hV, hV']
                  cases e : Nat.beq w w' with
                  | true => exact absurd (beq_eq _ _ e) q
                  | false => rfl
                rw [etw] at t
                exact Bool.noConfusion t
      refine Nat.le_trans (Found.Pnp99.mul_le_l' (pow_le_exp b hb _ _ hinj) _) ?_
      refine Nat.le_trans (Found.Pnp98.mul_le_r ?_ _) fc
      refine lsum_le _ _ _ (fun sg hs => bv_le _ _ (fun hc => ?_))
      have rg := allSeq_rng b k sg hs
      refine allI_of _ k (fun l hl => allI_of _ b (fun w hw => ?_))
      show (!(V (l * b + w)) || Nat.beq (sg l) w) = true
      cases eV : V (l * b + w) with
      | false => rfl
      | true =>
        cases chosen sg hs hc _ eV with
        | intro l' hl' =>
          have inj := var_inj b l l' w (sg l') hw (rg l' hl'.1) hl'.2
          rw [inj.1, inj.2, beq_self]
          rfl

/-- One off-diagonal edge variable: at most b^(k-2) transversal cliques contain it. -/
theorem pos_one (b k : Nat) (hb : 1 <= b) (v : Nat) (hv : offE (k * b) v = true) :
    lsum (fun sg => bv (xpos (k * b) b k sg v)) (allSeq b k) * (b * b) <= b ^ k := by
  have pc := pos_cover b k hb [v] (fun w hw => by
    cases mem_cons_cases hw with
    | inl q => rw [q]; exact hv
    | inr h2 => exact nomatch h2) (And.intro (fun _ h => nomatch h) True.intro)
  have dv := decode (k * b) v hv
  let V := inE (edgesOf (k * b) [v])
  have two : 2 <= cntI V (k * b) := by
    have p := pigeon V (k * b) [srcV (k * b) v, dstV (k * b) v]
      (And.intro (fun w hw e => ?_) (And.intro (fun _ h => nomatch h) True.intro)) (fun w hw => ?_)
    · exact p
    · cases mem_cons_cases hw with
      | inl q => exact dv.2.2.2 (e.trans q)
      | inr h2 => exact nomatch h2
    · cases mem_cons_cases hw with
      | inl q =>
        rw [q]
        refine And.intro dv.1 ?_
        show anyL (fun e => Nat.beq (srcV (k * b) v) e.1 || Nat.beq (srcV (k * b) v) e.2) [(srcV (k * b) v, dstV (k * b) v)] = true
        refine anyL_true _ _ ?_ _ (List.Mem.head _)
        show (Nat.beq (srcV (k * b) v) (srcV (k * b) v) || _) = true
        rw [beq_self]; rfl
      | inr h2 =>
        cases mem_cons_cases h2 with
        | inl q =>
          rw [q]
          refine And.intro dv.2.1 ?_
          refine anyL_true _ _ ?_ _ (List.Mem.head _)
          show (_ || Nat.beq (dstV (k * b) v) (dstV (k * b) v)) = true
          rw [beq_self]; exact or_true_r _
        | inr h3 => exact nomatch h3
  have e1 : lsum (fun sg => bv (xpos (k * b) b k sg v)) (allSeq b k) =
      lsum (fun sg => bv (allL (xpos (k * b) b k sg) [v])) (allSeq b k) := by
    refine Nat.le_antisymm (lsum_le _ _ _ (fun sg _ => ?_)) (lsum_le _ _ _ (fun sg _ => ?_))
    · show bv (xpos (k * b) b k sg v) <= bv (xpos (k * b) b k sg v && true)
      cases xpos (k * b) b k sg v <;> exact Nat.le_refl _
    · show bv (xpos (k * b) b k sg v && true) <= bv (xpos (k * b) b k sg v)
      cases xpos (k * b) b k sg v <;> exact Nat.le_refl _
  rw [e1]
  refine Nat.le_trans (Found.Pnp99.mul_le_l' ?_ _) pc.2
  refine Nat.le_trans (Nat.le_of_eq ?_) (pow_le_exp b hb 2 _ two)
  show b * b = 1 * b * b
  rw [Found.Pnp115.one_mul' b]

end Found.Pnp128

#print axioms Found.Pnp128.vtx_lt
#print axioms Found.Pnp128.pos_clique
#print axioms Found.Pnp128.pos_ends
#print axioms Found.Pnp128.pow_le_exp
#print axioms Found.Pnp128.allI_mem
#print axioms Found.Pnp128.pos_cover
#print axioms Found.Pnp128.pos_one
