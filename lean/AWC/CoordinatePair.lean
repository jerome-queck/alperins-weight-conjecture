module

public import AWC.NormalizePair
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic

/-! # Fractions and integral pairs on a Weierstrass curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate
variable {R S K Γ : Type*} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

def pair (U : WeierstrassCurve R) (p r : R[X]) : U.toAffine.CoordinateRing :=
  p • (1 : U.toAffine.CoordinateRing) + r • CoordinateRing.mk U.toAffine Y

def value (A : WeierstrassCurve K) (p r : K[X]) : A.toAffine.FunctionField :=
  aeval A.toAffine.genericX p + aeval A.toAffine.genericX r * A.toAffine.genericY

abbrev incl (A : WeierstrassCurve K) :=
  algebraMap A.toAffine.CoordinateRing A.toAffine.FunctionField

abbrev eval (U : WeierstrassCurve R) (i : R →+* K) :=
  (incl (U.map i)).comp (CoordinateRing.map U.toAffine i)

theorem eval_inj (U : WeierstrassCurve R) {i : R →+* K} (hi : Function.Injective i) :
    Function.Injective (eval U i) :=
  (IsFractionRing.injective _ _).comp (CoordinateRing.map_injective (W':=U.toAffine) hi)

theorem incl_pair (A : WeierstrassCurve K) (p r : K[X]) :
    incl A (pair A p r) = value A p r := by
  rw [incl,pair,map_add,Affine.algebraMap_smul_eq_mul,Affine.algebraMap_smul_eq_mul,
    map_one,mul_one,Affine.algebraMap_eq_aeval_genericX,Affine.algebraMap_eq_aeval_genericX]
  rw [value,Affine.genericY_def]

theorem eval_pair (U : WeierstrassCurve R) (i : R →+* K) (p r : R[X]) :
    eval U i (pair U p r) = value (U.map i) (p.map i) (r.map i) := by
  rw [← incl_pair,eval,RingHom.comp_apply,pair,pair,map_add,CoordinateRing.map_smul,
    CoordinateRing.map_smul,map_one,CoordinateRing.map_mk,map_X]

theorem value_ne (A : WeierstrassCurve K) {p r : K[X]} (h : p ≠ 0 ∨ r ≠ 0) :
    value A p r ≠ 0 := by
  rw [← incl_pair,ne_eq,map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  intro hz
  obtain ⟨hp,hr⟩ := CoordinateRing.smul_basis_eq_zero hz
  exact h.elim (fun f => f hp) (fun f => f hr)

theorem value_zero (A : WeierstrassCurve K) : value A 0 0 = 0 := by simp [value]

theorem value_scale (A : WeierstrassCurve K) (a : K) (p r : K[X]) :
    value A (C a * p) (C a * r) = algebraMap K _ a * value A p r := by
  rw [value,value,map_mul,map_mul,aeval_C,mul_add,mul_assoc]

theorem fractions (A : WeierstrassCurve K) (x : A.toAffine.FunctionField) :
    ∃ p r s t : K[X], value A s t ≠ 0 ∧ x = value A p r / value A s t := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective A.toAffine.CoordinateRing x
  obtain ⟨p,r,ha⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨s,t,hb'⟩ := CoordinateRing.exists_smul_basis_eq b
  refine ⟨p,r,s,t,?_⟩
  rw [← incl_pair,← incl_pair,show pair A p r = a from ha,show pair A s t = b from hb']
  exact ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero hb),he.symm⟩

end AWC.Ell
