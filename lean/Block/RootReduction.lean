-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.ReductionPlace
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A single reduction for blocks and Brauer characters

An m-th root is integral. If m is nonzero in k, a root reducing to
one is itself one, since otherwise its geometric sum would reduce to
both zero and m. Algebraic closure gives surjectivity by counting.
-/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function

variable {F k : Type*} [Field F] [Field k] {m : ℕ} [NeZero m]

def integralRoot (z : rootsOfUnity m F) : Integers F :=
  ⟨z.val.val, IsIntegral.of_pow (NeZero.pos m) (by
    rw [(mem_rootsOfUnity' m z.val).mp z.property]
    exact isIntegral_one)⟩

theorem integralRoot_pow (z : rootsOfUnity m F) : integralRoot z ^ m = 1 :=
  Subtype.ext ((mem_rootsOfUnity' m z.val).mp z.property)

def reduceRoot (σ : Integers F →+* k) (m : ℕ) [NeZero m] :
    rootsOfUnity m F →* rootsOfUnity m k where
  toFun z := rootsOfUnity.mkOfPowEq (σ (integralRoot z))
    (by rw [← map_pow, integralRoot_pow, map_one])
  map_one' := rootsOfUnity.coe_injective (map_one σ)
  map_mul' z w := rootsOfUnity.coe_injective (map_mul σ (integralRoot z) (integralRoot w))

variable [NeZero (m : k)]

theorem reduceRoot_injective (σ : Integers F →+* k) : Injective (reduceRoot σ m) := by
  refine (injective_iff_map_eq_one _).mpr fun z hz => ?_
  have h : σ (integralRoot z) = 1 := congrArg (fun a : rootsOfUnity m k => a.val.val) hz
  have hs := geom_sum_mul (integralRoot z) m
  rw [integralRoot_pow, sub_self, mul_eq_zero, sub_eq_zero] at hs
  rcases hs with hs | hs
  · apply (NeZero.ne (m : k) _).elim
    simpa [h] using congrArg σ hs
  exact rootsOfUnity.coe_injective (congrArg Subtype.val hs)

variable [CharZero F] [IsAlgClosed F] [IsAlgClosed k]

/-- The unique m-th root in F reducing to each m-th root in k. -/
def liftRoots (σ : Integers F →+* k) (m : ℕ) [NeZero m] [NeZero (m : k)] :
    rootsOfUnity m k ≃* rootsOfUnity m F :=
  (MulEquiv.ofBijective (reduceRoot σ m) (by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨reduceRoot_injective σ, by simp only [HasEnoughRootsOfUnity.natCard_rootsOfUnity]⟩)).symm

theorem liftRoots_spec (σ : Integers F →+* k) (z : rootsOfUnity m k) :
    σ (integralRoot (liftRoots σ m z)) = z.val.val :=
  congrArg (fun a : rootsOfUnity m k => a.val.val) ((liftRoots σ m).symm_apply_apply z)

end AWC.Block.Character
