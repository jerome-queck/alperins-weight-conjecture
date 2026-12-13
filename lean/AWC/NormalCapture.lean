module

public import AWC.CoverCount
public import Mathlib.FieldTheory.Normal.Closure

/-! # Capturing a prescribed element in a normal extension carrying a symmetry -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
open AWC.Curve
variable {Ω : Type} [Field Ω] [Algebra B Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic B Ω]

theorem fixed_base [CharZero B] {θ : B ≃+* B} (ht : IsOfFinOrder θ) :
    ∃ (D : Type) (_ : Field D) (_ : CharZero D) (_ : Algebra D B)
        (_ : FiniteDimensional D B) (_ : IsGalois D B) (f : Gal(B/D)),
      f.toRingEquiv = θ := by
  let H := Subgroup.zpowers θ
  let _ : Finite H := ht.finite_zpowers
  let D := FixedPoints.subfield H B
  let f : Gal(B/D) := { θ with
    commutes' := fun c => c.property (⟨θ,Subgroup.mem_zpowers θ⟩ : H) }
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,
    IsGalois.of_fixed_field B H,f,rfl⟩

theorem normal_over_base (D : Type) [Field D] [CharZero D] [Algebra D B]
    [FiniteDimensional D B] [IsGalois D B] (f : Gal(B/D)) (y : Ω) :
    ∃ (U : Type) (_ : Field U) (_ : Algebra B U) (_ : Algebra U Ω) (_ : IsScalarTower B U Ω)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U),
      Extends τ f.toRingEquiv ∧ y ∈ Set.range (algebraMap U Ω) := by
  let _ := ((algebraMap B Ω).comp (algebraMap D B)).toAlgebra
  let _ : IsScalarTower D B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure D Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans D B Ω⟩
  let L := B⟮y⟯
  let _ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=B) y)
  let _ := FiniteDimensional.trans D B L
  let U := normalClosure D L Ω
  let _ := ((algebraMap L U).comp (algebraMap B L)).toAlgebra
  let _ : IsScalarTower B L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ D B L U
  let _ := IsScalarTower.to₁₃₄ B L U Ω
  let _ := FiniteDimensional.right D B U
  let _ : IsGalois D U := ⟨⟩
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (K₁:=B) (F:=D) U f
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    IsGalois.tower_top_of_isGalois D B U,g.toRingEquiv,?_,?_⟩
  · intro c
    exact (g.restrictNormal_commutes B c).symm.trans
      (congrArg (algebraMap B U) (DFunLike.congr_fun hg c))
  exact ⟨algebraMap L U ⟨y,mem_adjoin_simple_self _ _⟩,by
    rw [← IsScalarTower.algebraMap_apply];rfl⟩

theorem capture [CharZero B] {θ : B ≃+* B} (ht : IsOfFinOrder θ) (y : Ω) :
    ∃ (U : Type) (_ : Field U) (_ : Algebra B U) (_ : Algebra U Ω) (_ : IsScalarTower B U Ω)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U),
      Extends τ θ ∧ y ∈ Set.range (algebraMap U Ω) := by
  obtain ⟨D,_,_,_,_,_,f,rfl⟩ := fixed_base ht
  exact normal_over_base D f y

end AWC.Arithmetic
