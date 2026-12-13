module

public import Block.Invariant
public import Block.Weights

/-! # The modular blockwise Alperin weight conjecture -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]

/-- A nonzero primitive idempotent in the centre of the group algebra. -/
structure IsBlock (E : k[G]) : Prop where
  central : Central E
  idempotent : IsIdempotentElem E
  nonzero : E ≠ 0
  primitive : ∀ F : k[G], Central F → IsIdempotentElem F → F * E = F → F = 0 ∨ F = E

variable [Finite G] {E : k[G]}

/-- Coefficient restriction to the normalizer, acting on the inflated module. -/
theorem weightSelected_iff_restriction (he : Central E) (X : Weight.Pair p k G) :
    weightSelected he (Quotient.mk _ X) ↔
      Selected (cut (N X.1.val) E)
        (inflate (π X.1.val) (QuotientGroup.mk'_surjective _) X.2.val) :=
  (selected_inflate _ _ _ _).symm

/-- The same assignment by the Brauer map. The coefficient of a normalizer
element outside the centralizer is set to zero before passing to the quotient. -/
theorem weightSelected_iff_brauer [Fact p.Prime] [CharP k p]
    (he : Central E) (X : Weight.Pair p k G) :
    weightSelected he (Quotient.mk _ X) ↔
      Selected (push (π X.1.val) (mark X.1.val (N X.1.val) E)) X.2.val := by
  change Selected (atSubgroup X.1.val E) X.2.val ↔ _
  rw [atSubgroup_eq X.1.property he]

end AWC.Block

namespace AWC
open scoped MonoidAlgebra
universe u

/-- Count simple modules and simultaneous conjugacy classes of weights in each block. -/
def BlockwiseAlperinWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] (E : k[G]) (h : Block.IsBlock E),
      Nat.card {X : SimpleClass k G // Block.Selected E X} =
        Nat.card {X : Weight.Classes p k G // Block.weightSelected h.central X}

end AWC
