-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GaussMotion
public import AWC.CurveMotion
public import AWC.ConstantValuation

/-! # Integral Weierstrass expansions at the Gauss valuation -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate

section
variable {R S K Γ : Type*} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

open AWC.Curve
variable {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}

theorem Gauss.integral (h : Gauss q A B r) {f g : K[X]} (hf : u (value A f g) ≤ 1) :
    ∃ F G : (v.valuationSubring)[X],
      F.map v.valuationSubring.subtype = f ∧ G.map v.valuationSubring.subtype = g := by
  by_cases hn : f ≠ 0 ∨ g ≠ 0
  · obtain ⟨a,F,G,_,rfl,rfl,he⟩ := q.normalize_pair hn
    have hr := h.pair F G
    have hz := value_ne B he
    rw [← hr.2] at hz
    have hu := le_antisymm hr.1 (not_lt.mp (mt (r.zero hr.1).mpr hz))
    rw [value_scale,map_mul,h.over.over,hu,mul_one] at hf
    exact ⟨C ⟨a,hf⟩ * F,C ⟨a,hf⟩ * G,by rw [Polynomial.map_mul,map_C];rfl,
      by rw [Polynomial.map_mul,map_C];rfl⟩
  push Not at hn
  exact ⟨0,0,by rw [hn.1,Polynomial.map_zero],by rw [hn.2,Polynomial.map_zero]⟩

theorem Red.add {x y : K} {a b : S} (h : Red q x a) (g : Red q y b) :
    Red q (x+y) (a+b) :=
  ⟨v.map_add_le h.1 g.1,by rw [q.add h.1 g.1,h.2,g.2]⟩

theorem Red.mul {x y : K} {a b : S} (h : Red q x a) (g : Red q y b) :
    Red q (x*y) (a*b) :=
  ⟨by rw [map_mul]; exact (mul_le_mul_of_nonneg_right h.1 zero_le).trans (by rw [one_mul]; exact g.1),by rw [q.mul h.1 g.1,h.2,g.2]⟩

theorem Red.pow {x : K} {a : S} (h : Red q x a) (n : ℕ) : Red q (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact ⟨(map_one _).le,q.one⟩
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Red.eval₂ {x : K} {a : S} (h : Red q x a)
    {i : R →+* K} {j : R →+* S} (hi : ∀ c, Red q (i c) (j c)) (f : R[X]) :
    Red q (f.eval₂ i x) (f.eval₂ j a) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval₂_add,eval₂_add]; exact hf.add hg
  | monomial n b => rw [eval₂_monomial,eval₂_monomial];exact (hi b).mul (h.pow _)

theorem Red.eval_map {x : K} {a : S} (h : Red q x a) (f : (v.valuationSubring)[X]) :
    Red q ((f.map v.valuationSubring.subtype).eval x) ((f.map q.hom).eval a) := by
  rw [Polynomial.eval_map,Polynomial.eval_map]
  exact h.eval₂ (fun c => ⟨c.property,rfl⟩) _

end

/-! ## Values in the residue field of an affine rational point -/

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
