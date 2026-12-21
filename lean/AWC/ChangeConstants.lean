-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CurveCoordinates
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Place

/-! # Extension of the constant field of an elliptic curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module IntermediateField
open scoped WeierstrassCurve
variable {K R : Type} [Field K] [Field R] [Algebra K R]
    {B : WeierstrassCurve K} {D : WeierstrassCurve R}

def changeField (h : B.map (algebraMap K R) = D) :
    B.toAffine.FunctionField →+* D.toAffine.FunctionField := by
  subst D
  exact Affine.FunctionField.map B.toAffine (algebraMap K R)

theorem changeField_x (h : B.map (algebraMap K R) = D) :
    changeField h B.toAffine.genericX = D.toAffine.genericX := by
  subst D
  exact Affine.FunctionField.map_genericX _ _

theorem changeField_y (h : B.map (algebraMap K R) = D) :
    changeField h B.toAffine.genericY = D.toAffine.genericY := by
  subst D
  exact Affine.FunctionField.map_genericY _ _

theorem changeField_const (h : B.map (algebraMap K R) = D) (c : K) :
    changeField h (algebraMap K _ c) = algebraMap R _ (algebraMap K R c) := by
  subst D
  exact Affine.FunctionField.map_algebraMap _ _ _

theorem changeField_place [DecidableEq K] [DecidableEq R] [B.IsElliptic] [D.IsElliptic]
    (h : B.map (algebraMap K R) = D) (V : Place R D.toAffine.FunctionField) (Q : B.toAffine.Point) :
    (V.valuation.comap (changeField h)).IsEquiv (place Q).valuation ↔
      V = place (transport h Q) := by
  subst D
  constructor
  · exact Affine.FunctionField.eq_pointEquivDegreeOnePlace_mapAlong_of_isEquiv _ _ _ _
  rintro rfl
  exact (Affine.FunctionField.comap_valuation_pointEquivDegreeOnePlace_map B.toAffine
    (algebraMap K R) Q) ▸ Valuation.IsEquiv.refl

attribute [local instance 2000] Algebra.toSMul

theorem changeField_degree
    [Algebra K D.toAffine.FunctionField] [IsScalarTower K R D.toAffine.FunctionField]
    [Algebra B.toAffine.FunctionField D.toAffine.FunctionField]
    [IsScalarTower K B.toAffine.FunctionField D.toAffine.FunctionField]
    (hx : algebraMap B.toAffine.FunctionField D.toAffine.FunctionField B.toAffine.genericX =
      D.toAffine.genericX) :
    finrank B.toAffine.FunctionField D.toAffine.FunctionField = finrank K R := by
  let f := IsScalarTower.toAlgHom K B.toAffine.FunctionField D.toAffine.FunctionField
  have h := relfinrank_mul_finrank_top
    (map_mono (f:=f) (show K⟮B.toAffine.genericX⟯ ≤ ⊤ from le_top))
  rw [relfinrank_map_map,relfinrank_top_right,x_degree,← f.fieldRange_eq_map,
    f.finrank_fieldRange (fun _ => rfl),adjoin_map,Set.image_singleton,
    show f B.toAffine.genericX = D.toAffine.genericX from hx,
    finrank_adjoin_simple_eq_finrank_mul_finrank_adjoin_simple (k:=K)
      D.toAffine.transcendental_genericX,x_degree] at h
  omega

end AWC.Ell
