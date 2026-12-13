module

public import AWC.NormalCapture

/-! # The finite extension generated after extending the constant field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]

variable {Ω : Type} [Field Ω] [Algebra B E] [Algebra B U] [Algebra E Ω] [Algebra U Ω]
    [Algebra B Ω] [IsScalarTower B U Ω] [IsScalarTower B E Ω]

theorem normal_compositum [Normal E Ω] [Normal B U] :
    Normal E (constantCompositum E U Ω) := by
  apply normal_iff_forall_map_le'.mpr
  intro σ
  rw [constantCompositum_def,adjoin_map,adjoin_le_iff]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  apply subset_adjoin
  exact ⟨_,(σ.restrictScalars B).restrictNormal_commutes U x⟩

theorem exchange [Algebra C E] [Algebra C Ω] [IsScalarTower C E Ω]
    (he : constantCompositum B C E = ⊤) (hu : constantCompositum E U Ω = ⊤) :
    constantCompositum U C Ω = ⊤ := by
  let M := constantCompositum U C Ω
  have hl : (IsScalarTower.toAlgHom B E Ω).fieldRange ≤ M.restrictScalars B := by
    rw [compositum_image he]
    exact (constantCompositum_le_iff _ _ _).mpr fun _ => algebraMap_mem_constantCompositum _ _ _ _
  let N : IntermediateField E Ω :=
    { M.toSubfield with algebraMap_mem' := fun e => hl ⟨e,rfl⟩ }
  have hn : constantCompositum E U Ω ≤ N :=
    (constantCompositum_le_iff _ _ _).mpr fun u => M.algebraMap_mem u
  rw [hu] at hn
  exact eq_top_iff.mpr fun x _ => hn (mem_top (x:=x))

variable {L : Type} [Field L] [Algebra E L] [Algebra L Ω] [IsScalarTower E L Ω]

theorem capture_generator [FiniteDimensional E L] [Algebra.IsSeparable E L] :
    ∃ y : Ω, ∀ W : IntermediateField E Ω, y ∈ W →
      ∃ (_ : Algebra L W) (_ : IsScalarTower L W Ω), IsScalarTower E L W := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element E L
  let f := IsScalarTower.toAlgHom E L Ω
  refine ⟨f x,fun W hw => ?_⟩
  have hl : f.fieldRange ≤ W := by
    rw [AlgHom.fieldRange_eq_map,← hx,adjoin_map,Set.image_singleton]
    exact adjoin_simple_le_iff.mpr hw
  let a := f.codRestrict W.toSubalgebra (fun t => hl ⟨t,rfl⟩)
  let _ := a.toAlgebra
  exact ⟨inferInstance,IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm⟩

end AWC.Arithmetic
