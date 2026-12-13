module

public import AWC.NormalCompositum

/-! # A finite arithmetic extension large enough to contain a given geometric cover -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
open AWC.Curve
variable {L : Type} [Field L] [Algebra B E] [Algebra E L] [Algebra.IsAlgebraic B E]
    [FiniteDimensional E L] [CharZero B]
attribute [local instance 2000] Algebra.toSMul

theorem capture_cover (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L]
    {θ : B ≃+* B} (ht : IsOfFinOrder θ) :
    ∃ (U V : Type) (_ : Field U) (_ : Field V) (_ : Algebra B U) (_ : Algebra E V)
      (_ : Algebra B V) (_ : Algebra U V) (_ : Algebra L V)
      (_ : IsScalarTower B U V) (_ : IsScalarTower B E V) (_ : IsScalarTower E L V)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (_ : FiniteDimensional E V)
      (_ : IsGalois E V) (τ : U ≃+* U), Extends τ θ ∧ constantCompositum E U V = ⊤ := by
  let Ω := AlgebraicClosure L
  let _ := ((algebraMap L Ω).comp (algebraMap E L)).toAlgebra
  let _ : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap E Ω).comp (algebraMap B E)).toAlgebra
  let _ : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure E Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans E L Ω⟩
  let _ := Algebra.IsAlgebraic.trans B E Ω
  let _ := Algebra.charZero_of_charZero B E
  obtain ⟨y,hy⟩ := capture_generator (E:=E) (L:=L) (Ω:=Ω)
  obtain ⟨U,_,_,_,_,_,_,τ,hτ,hu⟩ := capture ht y
  let V := constantCompositum E U Ω
  let _ := constantCompositumAlgebra E U Ω
  let _ := isScalarTower_constantCompositum E U Ω
  let _ := isScalarTower_base_constantCompositum B E U Ω
  have hv : constantCompositum E U V = ⊤ := (constantCompositum_eq_top_iff _ _ _ _).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k:=B) hv
  let _ := normal_compositum (B:=B) (U:=U) (E:=E) (Ω:=Ω)
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨_,_,_⟩ := hy V (algebraMap_mem_constantCompositum _ _ _ u)
  exact ⟨U,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨⟩,τ,hτ,hv⟩

end AWC.Arithmetic
