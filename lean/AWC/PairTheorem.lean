module

public import AWC.Theorem
public import AWC.WeightOrbits
public import AWC.Brauer

/-! # The numerical weight conjecture with simultaneous conjugacy of pairs -/

@[expose] public section
noncomputable section
namespace AWC
universe u

variable (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
  [Group G] [Finite G]

/-- The number of simple kG-module classes equals the number of weights
modulo simultaneous conjugation of the subgroup and projective simple class. -/
theorem alperin_weight_pairs :
    Nat.card (SimpleClass k G) = Nat.card (Weight.Classes p k G) :=
  (alperin_weight_card p k G).trans (Nat.card_congr (Weight.orbitEquiv p k G))

theorem alperin_weight_pair_bijection :
    Nonempty (SimpleClass k G ≃ Weight.Classes p k G) :=
  (alperin_weight_bijection p k G).map fun e => e.trans (Weight.orbitEquiv p k G)

/-- The equivalent version counting conjugacy classes of p-regular elements. -/
theorem alperin_weight_regular :
    Nat.card (Regular p G) = Nat.card (Weight.Classes p k G) :=
  (brauer p k G).symm.trans (alperin_weight_pairs p k G)

end AWC
