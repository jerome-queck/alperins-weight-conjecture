module

public import AWC.ConstantTower

/-! # Transport of the coordinate and label subfields -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra S E] [IsScalarTower S E L]

theorem map_separable (T : IntermediateField S E) (y : E) (hy : IsSeparable T y) :
    IsSeparable (T.map (IsScalarTower.toAlgHom S E L)) (algebraMap E L y) := by
  let f := IsScalarTower.toAlgHom S E L
  let a := (f.comp T.val).codRestrict (T.map f).toSubalgebra (fun z => ⟨z,z.property,rfl⟩)
  let _ := a.toAlgebra
  let _ : IsScalarTower T (T.map f) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g := IsScalarTower.toAlgHom T E L
  exact (hy.map g g.injective).tower_top (T.map f)

theorem map_separating (x : E) [Algebra.IsSeparable S⟮x⟯ E] (y : E) :
    IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y) := by
  have h := map_separable (L := L) S⟮x⟯ y (Algebra.IsSeparable.isSeparable _ _)
  rw [adjoin_map,Set.image_singleton] at h
  exact h

variable [Algebra K E] [Algebra K L] [IsScalarTower K E L]

theorem marked_map (x : E) (c : I → S) :
    (markedField K x c).map (IsScalarTower.toAlgHom K E L) =
      markedField K (algebraMap E L x) c := by
  rw [markedField,markedField,adjoin_map,Set.image_insert_eq,← Set.range_comp]
  congr 2
  apply congrArg Set.range
  funext i
  exact (IsScalarTower.algebraMap_apply S E L (c i)).symm

theorem marked_separable (x : E) (c : I → S) (y : markedField K x c) :
    IsSeparable (markedField K (algebraMap E L x) c) (algebraMap (markedField K x c) L y) := by
  rw [← marked_map,IsScalarTower.algebraMap_apply _ E]
  exact map_separable _ _ (isSeparable_algebraMap _)

end AWC.Curve
