/-
  lang/PSer — T47, cycle 541: formal power series over a commutative ring, pointwise (no funext):
  the Cauchy product GLnLocal.conv is commutative and associative.

    conv_one        conv c h 1 = c₀h₁ + c₁h₀
    conv_comm2, conv_comm    conv c h = conv h c          (two-step induction on the index, for all c, h)
    conv_sR_left    conv (sR c) h = sR (conv c h)
    conv_assoc      conv (conv a b) c = conv a (conv b c)  (a = a₀δ + sR a′)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.GLnLocal
import W1.lib.RingTac

namespace PSer

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

theorem conv_one (c h : Nat → R) : conv K c h 1 = K.add (K.mul (c 0) (h 1)) (K.mul (c 1) (h 0)) := rfl

theorem conv_comm2 : ∀ k (c h : Nat → R), conv K c h k = conv K h c k ∧ conv K c h (k + 1) = conv K h c (k + 1)
  | 0 => fun c h => ⟨K.mul_comm _ _, by
      show K.add (K.mul (c 0) (h 1)) (K.mul (c 1) (h 0)) = K.add (K.mul (h 0) (c 1)) (K.mul (h 1) (c 0)); lib_ring⟩
  | k + 1 => fun c h => by
    refine ⟨(conv_comm2 k c h).2, ?_⟩
    -- conv c h (k+2) = c₀h_{k+2} + conv c' h (k+1) = c₀h_{k+2} + conv h c' (k+1)
    --               = c₀h_{k+2} + h₀c_{k+2} + conv h' c' k
    show K.add (K.mul (c 0) (h (k + 1 + 1))) (conv K (fun i => c (i + 1)) h (k + 1)) =
      K.add (K.mul (h 0) (c (k + 1 + 1))) (conv K (fun i => h (i + 1)) c (k + 1))
    rw [(conv_comm2 k (fun i => c (i + 1)) h).2, (conv_comm2 k (fun i => h (i + 1)) c).2]
    show K.add (K.mul (c 0) (h (k + 1 + 1))) (K.add (K.mul (h 0) (c (k + 1 + 1))) (conv K (fun i => h (i + 1)) (fun i => c (i + 1)) k)) =
      K.add (K.mul (h 0) (c (k + 1 + 1))) (K.add (K.mul (c 0) (h (k + 1 + 1))) (conv K (fun i => c (i + 1)) (fun i => h (i + 1)) k))
    rw [(conv_comm2 k (fun i => h (i + 1)) (fun i => c (i + 1))).1]
    generalize conv K (fun i => c (i + 1)) (fun i => h (i + 1)) k = X
    lib_ring

theorem conv_comm (c h : Nat → R) (k : Nat) : conv K c h k = conv K h c k := (conv_comm2 K k c h).1

theorem conv_sR_left (c h : Nat → R) (k : Nat) : conv K (sR K c) h k = sR K (conv K c h) k := by
  rw [conv_comm, conv_sR]
  cases k with
  | zero => rfl
  | succ k => exact conv_comm K h c k

/-- conv a X = a₀·X + sR (conv a′ X) pointwise. -/
theorem conv_split (a X : Nat → R) : ∀ k, conv K a X k = K.add (K.mul (a 0) (X k)) (sR K (conv K (fun i => a (i + 1)) X) k)
  | 0 => by show K.mul (a 0) (X 0) = K.add (K.mul (a 0) (X 0)) K.zero; lib_ring
  | k + 1 => rfl

theorem conv_assoc : ∀ k (a b c : Nat → R), conv K (conv K a b) c k = conv K a (conv K b c) k
  | 0 => fun a b c => by show K.mul (K.mul (a 0) (b 0)) (c 0) = K.mul (a 0) (K.mul (b 0) (c 0)); lib_ring
  | k + 1 => fun a b c => by
    -- (conv a b) = a₀·b + sR (conv a′ b)
    have e1 : conv K (conv K a b) c (k + 1) =
        conv K (fun i => K.add (K.mul (a 0) (b i)) (sR K (conv K (fun i => a (i + 1)) b) i)) c (k + 1) :=
      conv_ext_left K _ _ c (conv_split K a b) (k + 1)
    rw [e1, conv_add_left, conv_smul_left, conv_sR_left]
    show K.add (K.mul (a 0) (conv K b c (k + 1))) (conv K (conv K (fun i => a (i + 1)) b) c k) =
      K.add (K.mul (a 0) (conv K b c (k + 1))) (conv K (fun i => a (i + 1)) (conv K b c) k)
    rw [conv_assoc k (fun i => a (i + 1)) b c]

end PSer

#print axioms PSer.conv_one
#print axioms PSer.conv_comm2
#print axioms PSer.conv_comm
#print axioms PSer.conv_sR_left
#print axioms PSer.conv_split
#print axioms PSer.conv_assoc
