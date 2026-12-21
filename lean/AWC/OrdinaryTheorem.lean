-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Theorem
public import Block.Correspondence
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The numerical Alperin weight conjecture with ordinary characters

The second component of a weight is now an irreducible character of
the normalizer quotient. Its degree has the full p-part of the quotient
order. Both the subgroup and the character are taken up to conjugation.
-/

@[expose] public section
noncomputable section
namespace AWC
universe u

variable (p : ℕ) [Fact p.Prime] (k F G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
  [Field F] [CharZero F] [IsAlgClosed F] [Group G] [Finite G]

/-- Counting follows from the correspondence, with no choice of a preferred prime. -/
theorem Ordinary.count (p : ℕ) [Fact p.Prime] (k F G : Type u)
    [Field k] [CharP k p] [IsAlgClosed k] [Field F] [CharZero F] [IsAlgClosed F]
    [Group G] [Finite G] :
    z k G = Nat.card (Ordinary.DefectZero p F G) := by
  obtain ⟨σ⟩ := Block.Character.reduction_exists F k
  exact Nat.card_congr (Equiv.ofBijective _ (Block.Character.choose_bijective p σ))

theorem alperin_weight_character_sum :
    letI := Fintype.ofFinite (MulAction.orbitRel.Quotient G (PSub p G))
    Nat.card (SimpleClass k G) =
      ∑ o : MulAction.orbitRel.Quotient G (PSub p G),
        Nat.card (Ordinary.ZChar p F (Local o.out.val)) := by
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G (PSub p G))
  rw [alperin_weight_sum p k G]
  exact Finset.sum_congr rfl fun o _ =>
    (Ordinary.count p k F (Local o.out.val)).trans (Nat.card_congr (Ordinary.characterEquiv p))

theorem alperin_weight_characters :
    Nat.card (SimpleClass k G) = Nat.card (Ordinary.Classes p F G) := by
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G (PSub p G))
  rw [← Nat.card_congr (Ordinary.orbitEquiv p F G),Ordinary.Representatives,Nat.card_sigma]
  exact alperin_weight_character_sum p k F G

theorem alperin_weight_character_bijection :
    Nonempty (SimpleClass k G ≃ Ordinary.Classes p F G) :=
  Finite.card_eq.mp (alperin_weight_characters p k F G)

theorem alperin_weight_ordinary :
    Nat.card (Regular p G) = Nat.card (Ordinary.Classes p F G) := by
  let K := AlgebraicClosure (ULift.{u} (ZMod p))
  exact (brauer p K G).symm.trans (alperin_weight_characters p K F G)

/-- The number of p-regular classes equals the number of weights defined
by ordinary complex characters. -/
theorem alperin_weight_complex (H : Type) [Group H] [Finite H] :
    Nat.card (Regular p H) = Nat.card (Ordinary.Classes p ℂ H) :=
  alperin_weight_ordinary p ℂ H

end AWC
