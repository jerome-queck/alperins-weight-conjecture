module

public import Block.Partition
public import Block.OrdinaryTheorem

/-! # The ordinary blockwise count in terms of Brauer induction -/

@[expose] public section
noncomputable section
namespace AWC
open Block.Character
open scoped MonoidAlgebra
universe u
variable (p : ℕ) [Fact p.Prime] (k F G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Field F] [IsAlgClosed F] [CharZero F] [Group G] [Finite G]

/-- The ordinary weight count with the full central-character test, for every
representative of the simultaneous conjugacy class. -/
theorem blockwise_alperin_weight_induction (σ : Integers F →+* k)
    (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {c : Ordinary.Classes p F G //
        ∀ W : Ordinary.Pair p F G, Quotient.mk _ W = c → Induces σ E W} := by
  rw [blockwise_alperin_weight_characters p k F G σ E h]
  apply Nat.card_congr
  apply (Equiv.refl _).subtypeEquiv
  intro c
  constructor
  · intro m W e
    exact (weight_induction σ h W).mp (e.symm ▸ m)
  · intro m
    induction c using Quotient.inductionOn with
    | _ W => exact (weight_induction σ h W).mpr (m W rfl)

end AWC
