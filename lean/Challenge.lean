-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CharacterStatement
public import Mathlib.Basic.Complex.Basic

/-!
# Comparator specification

The single placeholder below belongs to the challenge only. The solution in
CharacterSums.lean proves this statement without importing the challenge.
All project definitions used here are in AWC/CharacterStatement.lean.
-/

public section
namespace AWC
open Block.Character
open scoped MonoidAlgebra

/-- Alperin's blockwise weight conjecture with ordinary complex characters. -/
theorem blockwise_alperin_weight_character_sum (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharP k p] [IsAlgClosed k] :
    Nonempty (Integers ℂ →+* k) ∧
    ∀ (σ : Integers ℂ →+* k) (G : Type) [Group G] [Finite G] (B : k[G]),
      Block.IsBlock B →
        0 < Nat.card (BrauerValues p σ B) ∧
        Nat.card (BrauerValues p σ B) = Nat.card (LocalWeights p σ B) := by
  sorry

end AWC
