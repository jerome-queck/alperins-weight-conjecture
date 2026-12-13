module

public import Block.Assignment
public import Block.Theorem

/-! # Alperin's weight conjecture with ordinary characters in each block -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]
variable {E : k[G]}

/-- Transport between the two local descriptions of a weight in a specified block. -/
def weightCorrespondence (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (he : Central E) :
    WeightClasses p he ≃ {W : Ordinary.Classes p F G // assigned σ he W} := by
  let e : WeightClass p k G ≃ Ordinary.Representatives p F G :=
    Equiv.sigmaCongrRight fun _ => correspondence p σ
  let t := e.trans (Ordinary.orbitEquiv p F G)
  let f := Weight.orbitEquiv p k G
  have h (A : WeightClass p k G) :
      weightSelected he (f A) ↔ assigned σ he (t A) := by
    have m := (matches_iff σ A.2 (correspondence p σ A.2)).mpr rfl
    exact (assignment_iff (Q := A.1.out) (Y := A.2) he m).symm
  refine (f.symm.trans t).subtypeEquiv fun W => ?_
  obtain ⟨a,rfl⟩ := f.surjective W
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact h a

end AWC.Block.Character

namespace AWC
open scoped MonoidAlgebra
open Block.Character
universe u
variable (p : ℕ) [Fact p.Prime] (k F G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Field F] [IsAlgClosed F] [CharZero F] [Group G] [Finite G]

/-- The blockwise count with ordinary defect-zero characters, for any fixed
reduction of the algebraic integers to the modular coefficient field. -/
theorem blockwise_alperin_weight_characters (σ : Integers F →+* k)
    (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {W : Ordinary.Classes p F G // assigned σ h.central W} :=
  (blockwise_alperin_weight p k G E h).trans (Nat.card_congr (weightCorrespondence p σ h.central))

/-- A single reduction for complex characters works for every group and every block. -/
theorem blockwise_alperin_weight_complex (K : Type) [Field K] [CharP K p] [IsAlgClosed K] :
    ∃ σ : Integers ℂ →+* K, ∀ (H : Type) [Group H] [Finite H] (E : K[H]) (h : Block.IsBlock E),
      Nat.card {X : SimpleClass K H // Block.Selected E X} =
        Nat.card {W : Ordinary.Classes p ℂ H // assigned σ h.central W} := by
  obtain ⟨σ⟩ := reduction_exists ℂ K
  exact ⟨σ,fun H _ _ => blockwise_alperin_weight_characters p K ℂ H σ⟩

end AWC
