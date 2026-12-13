module

public import AWC.TrimSphere

/-! # The compositum of two finite Galois covers -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets

theorem joint_normal (F E M L : Type) [Field F] [Field E] [Field M] [Field L]
    [Algebra F E] [Algebra F M] [Algebra E L] [Algebra M L] [Algebra F L]
    [IsScalarTower F E L] [IsScalarTower F M L] [Normal F E] [Normal F M] [Normal F L] :
    Normal F (constantCompositum E M L) := by
  let N := constantCompositum E M L
  change Normal F (N.restrictScalars F)
  refine normal_iff_forall_map_le'.mpr ?_
  rintro σ _ ⟨x,hx,rfl⟩
  change σ x ∈ N
  change x ∈ constantCompositum E M L at hx
  rw [constantCompositum_def] at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    rw [← σ.restrictNormal_commutes M]
    exact algebraMap_mem_constantCompositum _ _ _ _
  | algebraMap x =>
    rw [← σ.restrictNormal_commutes E]
    exact N.algebraMap_mem _
  | add _ _ _ _ h1 h2 => rw [map_add];exact N.add_mem h1 h2
  | inv _ _ h1 => rw [map_inv₀];exact N.inv_mem h1
  | mul _ _ _ _ h1 h2 => rw [map_mul];exact N.mul_mem h1 h2

attribute [local instance 2000] Algebra.toSMul

theorem joint_exists (F E M : Type) [Field F] [Field E] [Field M] [CharZero F]
    [Algebra F E] [Algebra F M] [FiniteDimensional F E] [FiniteDimensional F M]
    [IsGalois F E] [IsGalois F M] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra E L) (_ : Algebra M L)
      (_ : IsScalarTower F E L) (_ : IsScalarTower F M L)
      (_ : FiniteDimensional F L) (_ : IsGalois F L), constantCompositum E M L = ⊤ := by
  let Ω := AlgebraicClosure E
  let _ := ((algebraMap E Ω).comp (algebraMap F E)).toAlgebra
  let _ : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans F E Ω⟩
  let f : M →ₐ[F] Ω := IsAlgClosed.lift
  let _ := f.toAlgebra
  let _ : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let L := constantCompositum E M Ω
  let _ := constantCompositumAlgebra E M Ω
  let _ := isScalarTower_constantCompositum E M Ω
  let _ := isScalarTower_base_constantCompositum F E M Ω
  have hl : constantCompositum E M L = ⊤ := (constantCompositum_eq_top_iff _ _ _ _).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k:=F) hl
  let _ := FiniteDimensional.trans F E L
  let _ := joint_normal F E M Ω
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,⟨⟩,hl⟩

end AWC.Arithmetic
