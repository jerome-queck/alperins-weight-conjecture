module

public import AWC.ChangeConstants
public import AWC.ExtendedSymmetry
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift

/-! # The composite of an elliptic function field and an algebraic constant extension -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module IntermediateField
open scoped WeierstrassCurve
variable {K R : Type} [Field K] [Field R] [Algebra K R]
    {B : WeierstrassCurve K} {D : WeierstrassCurve R}

attribute [local instance 2000] Algebra.toSMul
variable {U : Type} [Field U] [Algebra K U] [Algebra R U] [IsScalarTower K R U]
    [Algebra B.toAffine.FunctionField U] [IsScalarTower K B.toAffine.FunctionField U]

theorem lift_equation (h : B.map (algebraMap K R) = D) :
    (D⁄U).toAffine.Equation (algebraMap B.toAffine.FunctionField U B.toAffine.genericX)
      (algebraMap B.toAffine.FunctionField U B.toAffine.genericY) := by
  subst D
  have he : (B.map (algebraMap K R))⁄U = B⁄U :=
    B.map_baseChange (IsScalarTower.toAlgHom K R U)
  rw [he]
  exact (B.toAffine.baseChange_equation
    (IsScalarTower.toAlgHom K B.toAffine.FunctionField U).injective _ _).mpr
      B.toAffine.equation_genericX_genericY

theorem square [Algebra.IsAlgebraic K R] (h : B.map (algebraMap K R) = D) :
    ∃ (_ : Algebra B.toAffine.FunctionField D.toAffine.FunctionField)
      (_ : Algebra D.toAffine.FunctionField U) (_ : IsScalarTower R D.toAffine.FunctionField U)
      (_ : IsScalarTower B.toAffine.FunctionField D.toAffine.FunctionField U),
      algebraMap B.toAffine.FunctionField D.toAffine.FunctionField = changeField h := by
  have hx : Transcendental R (algebraMap B.toAffine.FunctionField U B.toAffine.genericX) :=
    Transcendental.extendScalars (R:=K) R ((transcendental_algebraMap_iff
      (algebraMap B.toAffine.FunctionField U).injective).mpr B.toAffine.transcendental_genericX)
  let f := Affine.functionFieldLift (lift_equation h) hx
  have H : algebraMap B.toAffine.FunctionField U = f.toRingHom.comp (changeField h) := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · rw [RingHom.comp_apply,changeField_const,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        f.commutes,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    · rw [RingHom.comp_apply,changeField_x]
      exact (Affine.functionFieldLift_genericX _ _).symm
    · rw [RingHom.comp_apply,changeField_y]
      exact (Affine.functionFieldLift_genericY _ _).symm
  let _ := (changeField h).toAlgebra
  let _ := f.toRingHom.toAlgebra
  exact ⟨inferInstance,inferInstance,IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm,
    IsScalarTower.of_algebraMap_eq' H,rfl⟩

variable [Algebra B.toAffine.FunctionField D.toAffine.FunctionField]
    [Algebra D.toAffine.FunctionField U] [IsScalarTower R D.toAffine.FunctionField U]
    [IsScalarTower B.toAffine.FunctionField D.toAffine.FunctionField U]

omit [Algebra K R] [Algebra K U] [IsScalarTower K R U] [IsScalarTower K B.toAffine.FunctionField U] in
theorem generated_by_coords
    (hx : algebraMap B.toAffine.FunctionField D.toAffine.FunctionField B.toAffine.genericX =
      D.toAffine.genericX)
    (hy : algebraMap B.toAffine.FunctionField D.toAffine.FunctionField B.toAffine.genericY =
      D.toAffine.genericY) :
    Arithmetic.Generated B.toAffine.FunctionField R D.toAffine.FunctionField U := by
  intro f hf e
  have hg : f.toRingEquiv.toRingHom.comp (algebraMap D.toAffine.FunctionField U) =
      algebraMap D.toAffine.FunctionField U := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
      exact hf _
    · rw [RingHom.comp_apply,← hx,← IsScalarTower.algebraMap_apply]
      exact f.commutes _
    · rw [RingHom.comp_apply,← hy,← IsScalarTower.algebraMap_apply]
      exact f.commutes _
  exact DFunLike.congr_fun hg e

end AWC.Ell
