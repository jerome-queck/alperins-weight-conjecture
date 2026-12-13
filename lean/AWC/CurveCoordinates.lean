module

public import AWC.CarriesMarks
public import AWC.IndependentBase
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank

/-! # A separating coordinate of degree two, and its values at the marks -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti TauCeti.AlgebraicGeometry
open Module IntermediateField
open scoped WeierstrassCurve
variable {K S Γ : Type} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}
    {A : WeierstrassCurve K} {B : WeierstrassCurve S} [A.IsElliptic] [B.IsElliptic]
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}

open scoped RatFunc Polynomial

omit [A.IsElliptic] in
theorem x_degree (A : WeierstrassCurve K) :
    finrank K⟮A.toAffine.genericX⟯ A.toAffine.FunctionField = 2 := by
  have h := finrank_adjoin_algebraMap_X (k:=K) (F:=A.toAffine.FunctionField)
  have he : algebraMap (RatFunc K) A.toAffine.FunctionField RatFunc.X = A.toAffine.genericX := by
    rw [← RatFunc.algebraMap_X,← IsScalarTower.algebraMap_apply K[X] (RatFunc K),
      Affine.algebraMap_eq_aeval_genericX,Polynomial.aeval_X]
  rw [he] at h
  exact h.trans (Affine.finrank_functionField _ _)

theorem x_order {P : A.toAffine.Point} (h : P ≠ 0) {c : K} (he : P.xCoord = c) :
    0 < (place P).ord (A.toAffine.genericX - algebraMap K _ c) := by
  subst c
  exact ((place P).valuation_lt_one_iff_ord_pos
    (sub_ne_zero.mpr (A.toAffine.genericX_ne_algebraMap _))).mp (small_x h)

theorem degree_place (P : A.toAffine.Point) : (place P).degree = 1 :=
  (A.toAffine.pointEquivDegreeOnePlace P).property

def xUnit (A : WeierstrassCurve K) : A.toAffine.FunctionFieldˣ :=
  Units.mk0 _ (A.toAffine.transcendental_genericX.ne_zero)

end AWC.Ell
