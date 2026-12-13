module

public import AWC.FillingReduction
public import AWC.FillingTheorem
public import AWC.Weights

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

/-- Existence of sphere covers with the required number of homomorphisms. -/
theorem sphere_existence : SphereExistence := Surface.existence_of_filling Surface.filling

/-- Alperin's weight conjecture in its global, numerical form. -/
theorem alperin_weight : AlperinWeight.{u} :=
  alperin_of_existence sphere_existence

variable (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
  [Group G] [Finite G]

/-- Equality of the two finite cardinalities. -/
theorem alperin_weight_card :
    Nat.card (SimpleClass k G) = Nat.card (WeightClass p k G) :=
  (holds_iff_card p k G).mp (alperin_weight p k G)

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

end AWC
