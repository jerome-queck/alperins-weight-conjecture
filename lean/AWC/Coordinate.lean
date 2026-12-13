module

public import AWC.PowerSubfield

/-! # Columns for a separating coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}


def localCoord (x : L) (c : I → S) (i : I) := x - algebraMap S L (c i)

theorem contains_coord [Nonempty I] (x : L) (c : I → S) :
    ∀ z : S⟮x⟯, algebraMap S⟮x⟯ L z ∈ (compositum S K (localCoord x c)).toSubfield := by
  let H := IntermediateField.adjoin K (Set.range (localCoord x c))
  let D := compositum S K (localCoord x c)
  have hc (a : S) : algebraMap S L a ∈ D.toSubfield :=
    IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩
  let i : I := Classical.arbitrary I
  have hu : localCoord x c i ∈ H := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  have hx : x ∈ D := by
    have hv : localCoord x c i ∈ D := D.algebraMap_mem (⟨_,hu⟩ : H)
    simpa [localCoord] using D.add_mem hv (hc (c i))
  exact fun z => (adjoin_simple_le_iff (K := D.toSubfield.toIntermediateField hc)).mpr hx z.property

theorem comp_tower (K S : Type*) [Field K] [Field S] [Algebra K L] [Algebra S L]
    (u : I → L) : IsScalarTower K (compositum S K u) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem coord_bound [Nonempty I] [FiniteDimensional E L] [IsPurelyInseparable K L]
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y)) :
    finrank (compositum S K (localCoord x c)) L ≤ finrank E L := by
  let D := compositum S K (localCoord x c)
  let _ := comp_tower K S (localCoord x c)
  let _ : IsPurelyInseparable D.toSubfield L := IsPurelyInseparable.tower_top K D L
  exact Nat.le_of_dvd finrank_pos (separable_dvd D.toSubfield (contains_coord (K := K) x c) hsep)

theorem coord_rank [Nonempty I] [FiniteDimensional E L] [ExpChar S p] [ExpChar L p]
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] (h : TauCeti.IsFunctionField S L)
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y))
    {b : ℕ} (hb : b * p^s =
      finrank (iterateFrobenius L p s).fieldRange
        (compositum S (iterateFrobenius L p s).fieldRange (localCoord x c))) :
    powerDegree S p s ≤ b * finrank E L := by
  let A := (iterateFrobenius L p s).fieldRange
  let D := compositum S A (localCoord x c)
  let _ := pure_fieldRange L p s
  let _ := comp_tower A S (localCoord x c)
  have he : p^s * powerDegree S p s = b * p^s * finrank D L := by
    rw [hb,← powerDegree_function h,finrank_mul_finrank]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (expChar_pos L p) s)
  rw [he, mul_comm b (p^s),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (coord_bound x c hsep))

end AWC.Curve
