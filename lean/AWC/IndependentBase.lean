module

public import AWC.RationalBase
public import AWC.ResidueLower

/-! # Separable label fields contribute no loss to the genus bound -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField TauCeti
variable {F S E : Type*} [Field F] [Field S] [Field E]
  [Algebra F S] [Algebra S E] [Algebra F E] [IsScalarTower F S E]
  {x : E}

variable {κ J : Type*} [Field κ] [Algebra κ F] [Algebra κ E] [IsScalarTower κ F E]
    [FiniteDimensional F S] {c : J → S}

theorem label_bound (F : Type*) [Field F] [Algebra F S] [Algebra F E] [Algebra κ F]
    [IsScalarTower κ F E] [IsScalarTower F S E] [FiniteDimensional F S]
    {p h d : ℕ} (hx : Transcendental S x)
    (hs : ∀ y, IsSeparable (markedField κ x c) (algebraMap F E y))
    (hd : ∀ j : ℕ, p^j ∣ finrank F S * finrank S⟮x⟯ E * d → j ≤ h) :
    LabelBound κ x c p h d := by
  let B := markedField κ x c
  let M := (separableClosure B E).toSubfield
  have hm : F⟮x⟯.toSubfield ≤ M := by
    apply adjoin_le_subfield
    · rintro _ ⟨y,rfl⟩
      exact hs y
    · apply Set.singleton_subset_iff.mpr
      have hb : x ∈ B := subset_adjoin _ _ (Set.mem_insert _ _)
      exact (isSeparable_algebraMap (F := B) (K := E) (⟨x,hb⟩ : B))
  refine ⟨F⟮x⟯.restrictScalars κ,fun y => hm y.property,?_⟩
  change ∀ j, p^j ∣ finrank F⟮x⟯ E * d → j ≤ h
  rwa [degree_over_constant_subfield F hx]

end AWC.Curve
