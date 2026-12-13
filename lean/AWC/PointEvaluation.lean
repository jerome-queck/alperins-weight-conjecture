module

public import AWC.IntegralPair
public import AWC.CurveMotion
public import AWC.ConstantValuation

/-! # Values in the residue field of an affine rational point -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate
variable {R S K Γ : Type} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

open AWC.Curve
variable {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}


open TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open Affine.Point (xCoord_some yCoord_some eq_of_coords)
variable [A.IsElliptic] [B.IsElliptic]

variable {D : Type} [Field D] [Algebra K D]

theorem Red.constant (P : Place K D) (c : K) :
    Red (atPlace P) (algebraMap K D c) (algebraMap K P.ResidueField c) :=
  ⟨Valuation.IsTrivialOn.valuation_algebraMap_le_one P.valuation c,atPlace_const _ _⟩

theorem Red.at_const {P : Place K D} {d : D} {c : K}
    (h : P.valuation (d - algebraMap K D c) < 1) :
    Red (atPlace P) d (algebraMap K P.ResidueField c) := by
  have hc := Red.constant P c
  have hd : P.valuation d ≤ 1 := by
    simpa using P.valuation.map_add_le h.le hc.1
  exact ⟨hd,((atPlace P).eq hd hc.1).mpr h |>.trans hc.2⟩

theorem Red.ateval {P : Place K D} {d : D} {c : K}
    (h : Red (atPlace P) d (algebraMap K P.ResidueField c)) (f : K[X]) :
    Red (atPlace P) (aeval d f) (algebraMap K P.ResidueField (f.eval c)) := by
  rw [aeval_def,← eval₂_at_apply]
  exact h.eval₂ (Red.constant P) _

theorem small_x {P : A.toAffine.Point} (hp : P ≠ 0) :
    (place P).valuation (A.toAffine.genericX - algebraMap K _ P.xCoord) < 1 := by
  obtain ⟨x,y,e,rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hp
  rw [place,Affine.coe_pointEquivDegreeOnePlace_some,xCoord_some]
  exact Affine.valuation_pointPlace_genericX_sub_lt_one _ e.left

theorem small_y {P : A.toAffine.Point} (hp : P ≠ 0) :
    (place P).valuation (A.toAffine.genericY - algebraMap K _ P.yCoord) < 1 := by
  obtain ⟨x,y,e,rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hp
  rw [place,Affine.coe_pointEquivDegreeOnePlace_some,yCoord_some]
  exact Affine.valuation_pointPlace_genericY_sub_lt_one _ e.left

theorem vanishes_iff {P : A.toAffine.Point} (hp : P ≠ 0) (f g : K[X]) :
    (place P).valuation (value A f g) < 1 ↔
      f.eval P.xCoord + g.eval P.xCoord * P.yCoord = 0 := by
  have hx := Red.at_const (small_x hp)
  have hy := Red.at_const (small_y hp)
  have hr := (hx.ateval f).add ((hx.ateval g).mul hy)
  rw [value,← (atPlace _).zero hr.1,hr.2,← map_mul,← map_add]
  exact map_eq_zero_iff _ (algebraMap K _).injective

theorem Special.vanishes [DecidableEq K] [DecidableEq S] (s : Special q A B)
    {P : A.toAffine.Point} (hp : s.hom P ≠ 0) (F G : (v.valuationSubring)[X])
    (he : (place P).valuation
      (value A (F.map v.valuationSubring.subtype) (G.map v.valuationSubring.subtype)) < 1) :
    (place (s.hom P)).valuation (value B (F.map q.hom) (G.map q.hom)) < 1 := by
  obtain ⟨hn,hx⟩ := s.nonzero.mp hp
  obtain ⟨hy,hx',hy'⟩ := s.info hp
  have h : Red q P.xCoord (s.hom P).xCoord := ⟨hx,hx'.symm⟩
  have hr := (h.eval_map F).add ((h.eval_map G).mul ⟨hy,hy'.symm⟩)
  rw [vanishes_iff hn] at he
  rw [vanishes_iff hp,← hr.2,he,q.at_zero]

end AWC.Ell
