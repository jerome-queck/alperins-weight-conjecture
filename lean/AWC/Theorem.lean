-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Theorem

/-!
# Alperin's numerical weight conjecture

For a finite group G over an algebraically closed field of prime
characteristic p, the number of irreducible representations up to
isomorphism equals the number of conjugacy classes of weights.

A weight class is represented by a p-subgroup Q up to conjugacy
together with an isomorphism class of simple projective modules
over the group algebra of its normalizer quotient. No block is specified.
-/

@[expose] public section
noncomputable section
namespace AWC
universe u

open scoped MonoidAlgebra

variable (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
  [Group G] [Finite G]

/-- The number of simple kG-module classes equals the number of weights
modulo simultaneous conjugation of the subgroup and projective simple class. -/
theorem alperin_weight_pairs :
    Nat.card (SimpleClass k G) = Nat.card (Weight.Classes p k G) := by
  rw [← Block.simpleCount_one, ← Nat.card_congr (Block.weights_one p k G)]
  exact central_idempotent_weight_card p k G 1 central_one .one

/-- Equality of the two finite cardinalities. -/
theorem alperin_weight_card :
    Nat.card (SimpleClass k G) = Nat.card (WeightClass p k G) :=
  (alperin_weight_pairs p k G).trans (Nat.card_congr (Weight.orbitEquiv p k G).symm)

/-- Alperin's weight conjecture in its global, numerical form. -/
theorem alperin_weight : AlperinWeight.{u} :=
  fun p _ k G _ _ _ _ _ => (holds_iff_card p k G).mpr (alperin_weight_card p k G)

/-- An equivalent formulation as existence of a bijection. -/
theorem alperin_weight_bijection :
    Nonempty (SimpleClass k G ≃ WeightClass p k G) :=
  (holds_iff_bijection p k G).mp (alperin_weight p k G)

/-- The sum over representatives of the conjugacy classes of p-subgroups. -/
theorem alperin_weight_sum :
    letI := Fintype.ofFinite (MulAction.orbitRel.Quotient G (PSub p G))
    Nat.card (SimpleClass k G) =
      ∑ o : MulAction.orbitRel.Quotient G (PSub p G),
        Nat.card (ProjectiveClasses k (Local o.out.val)) := by
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G (PSub p G))
  rw [alperin_weight_card p k G,WeightClass,Nat.card_sigma]

theorem alperin_weight_pair_bijection :
    Nonempty (SimpleClass k G ≃ Weight.Classes p k G) :=
  (alperin_weight_bijection p k G).map fun e => e.trans (Weight.orbitEquiv p k G)

/-- The equivalent version counting conjugacy classes of p-regular elements. -/
theorem alperin_weight_regular :
    Nat.card (Regular p G) = Nat.card (Weight.Classes p k G) :=
  (brauer p k G).symm.trans (alperin_weight_pairs p k G)

end AWC
