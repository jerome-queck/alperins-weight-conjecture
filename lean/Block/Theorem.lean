-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Statement
public import Block.Induction
public import Block.Divisibility

/-! # Alperin's weight conjecture, block by block -/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
universe u
variable (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] (E : k[G])

/-- Equality for arbitrary central idempotents, including sums of blocks. -/
theorem central_idempotent_weight_card (he : Central E) (hi : IsIdempotentElem E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {X : Weight.Classes p k G // Block.weightSelected he X} :=
  Block.blockwise_of_criterion p (Block.Marked.criterion p) he hi

/-- The blockwise weight equality, for every finite group and every prime. -/
theorem blockwise_alperin_weight : BlockwiseAlperinWeight.{u} :=
  fun p _ k G _ _ _ _ _ E h => central_idempotent_weight_card p k G E h.central h.idempotent

/-- A bijection exists for each block. No canonicity or equivariance is asserted. -/
theorem blockwise_alperin_weight_bijection (h : Block.IsBlock E) :
    Nonempty ({X : SimpleClass k G // Block.Selected E X} ≃ Block.WeightClasses p h.central) :=
  Block.bijection_of_criterion p (Block.Marked.criterion p) h.central h.idempotent

end AWC
