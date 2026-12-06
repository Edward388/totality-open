/-
  lang/Trunc — T47, cycle 558: the truncated power series ring R[q]/(q^M) as a DetChain.CRing (no funext, no quotients).

    Tup R M         R^M as iterated pairs; nth a k (zero for k ≥ M), tab f (first M values of f)
    nth_tab, tup_ext    nth (tab f) k = f k for k < M; tuples with equal nth below M are equal
    conv_dep_left       conv d h m depends only on d 0 … d m
    conv_delta          conv δ h k = h k
    TR K M          the ring: pointwise add, Cauchy product truncated at M
  Every identity proved "in every commutative ring with q^M = 0" becomes an identity of the first M coefficients here.
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PSer
import W1.lang.Eta32

namespace Trunc

open GLnLocal

def Tup (R : Type) : Nat → Type
  | 0 => Unit
  | M + 1 => R × Tup R M

variable {R : Type} (K : DetChain.CRing R)

def nth : (M : Nat) → Tup R M → Nat → R
  | 0, _, _ => K.zero
  | M + 1, a, 0 => (show R × Tup R M from a).1
  | M + 1, a, k + 1 => nth M (show R × Tup R M from a).2 k

def tab : (M : Nat) → (Nat → R) → Tup R M
  | 0, _ => ()
  | M + 1, f => (Prod.mk (f 0) (tab M (fun k => f (k + 1))) : R × Tup R M)

theorem nth_tab : ∀ M (f : Nat → R) k, k < M → nth K M (tab M f) k = f k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | M + 1, f, k + 1, h => nth_tab M (fun k => f (k + 1)) k (Nat.lt_of_succ_lt_succ h)

theorem tup_ext : ∀ M (a b : Tup R M), (∀ k, k < M → nth K M a k = nth K M b k) → a = b
  | 0, _, _, _ => rfl
  | M + 1, a, b, h => by
    have h0 : (show R × Tup R M from a).1 = (show R × Tup R M from b).1 := h 0 (Nat.zero_lt_succ M)
    have h1 : (show R × Tup R M from a).2 = (show R × Tup R M from b).2 :=
      tup_ext M _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
    show (Prod.mk (show R × Tup R M from a).1 (show R × Tup R M from a).2 : R × Tup R M) =
      Prod.mk (show R × Tup R M from b).1 (show R × Tup R M from b).2
    rw [h0, h1]

theorem conv_dep_left (d d' h : Nat → R) (m : Nat) (hd : ∀ j, j ≤ m → d j = d' j) : conv K d h m = conv K d' h m := by
  rw [PSer.conv_comm K d h, PSer.conv_comm K d' h]; exact conv_dep K h d d' m hd

theorem conv_delta (h : Nat → R) : ∀ k, conv K (delta K) h k = h k
  | 0 => K.one_mul _
  | k + 1 => by
    show K.add (K.mul K.one (h (k + 1))) (conv K (fun i => delta K (i + 1)) h k) = h (k + 1)
    rw [conv_zero_left K (fun i => delta K (i + 1)) h (fun _ => rfl) k, K.one_mul, DetChain.add_zero']

variable (M : Nat)

def tadd (a b : Tup R M) : Tup R M := tab M (fun k => K.add (nth K M a k) (nth K M b k))
def tmul (a b : Tup R M) : Tup R M := tab M (fun k => conv K (nth K M a) (nth K M b) k)

theorem lt_of_le_lt {j k : Nat} (h1 : j ≤ k) (h2 : k < M) : j < M := Nat.lt_of_le_of_lt h1 h2

def TR : DetChain.CRing (Tup R M) where
  add := tadd K M
  mul := tmul K M
  neg := fun a => tab M (fun k => K.neg (nth K M a k))
  zero := tab M (fun _ => K.zero)
  one := tab M (delta K)
  add_assoc := fun a b c => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = nth K M (tab M _) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk]
    show K.add (nth K M (tab M _) k) (nth K M c k) = K.add (nth K M a k) (nth K M (tab M _) k)
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk]; exact K.add_assoc _ _ _)
  add_comm := fun a b => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = nth K M (tab M _) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk]; exact K.add_comm _ _)
  zero_add := fun a => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = _
    rw [nth_tab K M _ k hk]
    show K.add (nth K M (tab M _) k) (nth K M a k) = _
    rw [nth_tab K M _ k hk]; exact K.zero_add _)
  add_neg := fun a => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = nth K M (tab M _) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk, nth_tab K M _ k hk]; exact K.add_neg _)
  mul_assoc := fun a b c => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = nth K M (tab M _) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk]
    show conv K (nth K M (tab M (fun k => conv K (nth K M a) (nth K M b) k))) (nth K M c) k =
      conv K (nth K M a) (nth K M (tab M (fun k => conv K (nth K M b) (nth K M c) k))) k
    rw [conv_dep_left K _ (conv K (nth K M a) (nth K M b)) _ k (fun j hj => nth_tab K M _ j (lt_of_le_lt M hj hk)),
      conv_dep K _ _ (conv K (nth K M b) (nth K M c)) k (fun j hj => nth_tab K M _ j (lt_of_le_lt M hj hk))]
    exact PSer.conv_assoc K k _ _ _)
  mul_comm := fun a b => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M _) k = nth K M (tab M _) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk]; exact PSer.conv_comm K _ _ k)
  one_mul := fun a => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M (fun k => conv K (nth K M (tab M (delta K))) (nth K M a) k)) k = _
    rw [nth_tab K M _ k hk, conv_dep_left K _ (delta K) _ k (fun j hj => nth_tab K M _ j (lt_of_le_lt M hj hk))]
    exact conv_delta K _ k)
  distrib := fun a b c => tup_ext K M _ _ (fun k hk => by
    show nth K M (tab M (fun k => conv K (nth K M a) (nth K M (tab M (fun k => K.add (nth K M b k) (nth K M c k)))) k)) k =
      nth K M (tab M (fun k => K.add (nth K M (tab M (fun k => conv K (nth K M a) (nth K M b) k)) k)
        (nth K M (tab M (fun k => conv K (nth K M a) (nth K M c) k)) k))) k
    rw [nth_tab K M _ k hk, nth_tab K M _ k hk, nth_tab K M _ k hk, nth_tab K M _ k hk,
      conv_dep K _ _ (fun i => K.add (nth K M b i) (nth K M c i)) k (fun j hj => nth_tab K M _ j (lt_of_le_lt M hj hk))]
    exact conv_add K _ _ _ k)

end Trunc

#print axioms Trunc.nth_tab
#print axioms Trunc.tup_ext
#print axioms Trunc.conv_dep_left
#print axioms Trunc.conv_delta
#print axioms Trunc.TR
