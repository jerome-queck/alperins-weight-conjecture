-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PrimitivePolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import AWC.Chart
public import AWC.GoodCurve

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

/-! ## The Gauss valuation with residue field the function field of the reduction -/

section
variable (q) (U : WeierstrassCurve v.valuationSubring)

theorem normal_value (p r : K[X]) (hn : value (U.map v.valuationSubring.subtype) p r ≠ 0) :
    ∃ (a : K) (b : U.toAffine.CoordinateRing), a ≠ 0 ∧ eval U q.hom b ≠ 0 ∧
      value (U.map v.valuationSubring.subtype) p r =
        algebraMap K _ a * eval U v.valuationSubring.subtype b := by
  have h : p ≠ 0 ∨ r ≠ 0 := by
    by_contra! he
    exact hn (by rw [he.1,he.2,value_zero])
  obtain ⟨a,F,G,ha,hf,hg,hs⟩ := q.normalize_pair h
  exact ⟨a,pair U F G,ha,by rw [eval_pair];exact value_ne _ hs,
    by rw [eval_pair,hf,hg,value_scale]⟩

def gauss : Chart q U.toAffine.CoordinateRing
    (U.map v.valuationSubring.subtype).toAffine.FunctionField (U.map q.hom).toAffine.FunctionField where
  inc := eval U v.valuationSubring.subtype
  ev := eval U q.hom
  inj := eval_inj U v.valuationSubring.subtype_injective
  scalar a ha := by
    refine ⟨pair U (C ⟨a,ha⟩) 0,?_,?_⟩ <;>
      simp only [eval_pair,map_C,Polynomial.map_zero,value,aeval_C,map_zero,zero_mul,add_zero] <;> rfl
  factors x := by
    by_cases hx : x = 0
    · exact ⟨0,1,1,by simp,by simp,by simp [hx]⟩
    obtain ⟨p,r,s,t,hd,rfl⟩ := fractions _ x
    have hu : value (U.map v.valuationSubring.subtype) p r ≠ 0 := by
      intro he;exact hx (by rw [he,zero_div])
    obtain ⟨a,b,_,hb,hb'⟩ := normal_value q U p r hu
    obtain ⟨d,c,_,hc,hc'⟩ := normal_value q U s t hd
    exact ⟨a/d,b,c,hb,hc,by rw [hb',hc',map_div₀,div_mul_div_comm]⟩
  covers x := by
    obtain ⟨p,r,s,t,hd,rfl⟩ := fractions _ x
    obtain ⟨p,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective p
    obtain ⟨r,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective r
    obtain ⟨s,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective s
    obtain ⟨t,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective t
    exact ⟨pair U p r,pair U s t,by rw [eval_pair];exact hd,by rw [eval_pair,eval_pair]⟩

theorem at_pair (F G : (v.valuationSubring)[X]) :
    (gauss q U).At (value (U.map v.valuationSubring.subtype) (F.map v.valuationSubring.subtype)
      (G.map v.valuationSubring.subtype))
      (value (U.map q.hom) (F.map q.hom) (G.map q.hom)) := by
  rw [← eval_pair,← eval_pair]
  exact (gauss q U).at_inc _

end

/-! ## A test on the two generic coordinates for compatibility of automorphisms -/

open AWC.Curve
variable {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}

def Red {M N : Type*} [Field M] [Field N] {t : Valuation M Γ}
    (s : Reduction t N) (x : M) (y : N) : Prop := t x ≤ 1 ∧ s.red x = y

structure Gauss (q : Reduction v S) (A : WeierstrassCurve K) (B : WeierstrassCurve S)
    {u : Valuation A.toAffine.FunctionField Γ} (r : Reduction u B.toAffine.FunctionField) : Prop where
  over : Prolongation q r
  pair : ∀ f g : (v.valuationSubring)[X],
    Red r (value A (f.map v.valuationSubring.subtype) (g.map v.valuationSubring.subtype))
      (value B (f.map q.hom) (g.map q.hom))
  motion : ∀ {β : K ≃+* K} {δ : S ≃+* S} {σ : A.toAffine.FunctionField ≃+* A.toAffine.FunctionField}
    {ρ : B.toAffine.FunctionField ≃+* B.toAffine.FunctionField},
    Lifts q β δ → Extends σ β → Extends ρ δ →
    Red r (σ A.toAffine.genericX) (ρ B.toAffine.genericX) →
    Red r (σ A.toAffine.genericY) (ρ B.toAffine.genericY) → Lifts r σ ρ

section
variable (q) (U : WeierstrassCurve v.valuationSubring)
local notation "i" => v.valuationSubring.subtype
local notation "A₁" => U.map i
local notation "A₂" => U.map q.hom

theorem chart_motion {β : K ≃+* K} {δ : S ≃+* S}
    {σ : (A₁).toAffine.FunctionField ≃+* (A₁).toAffine.FunctionField}
    {ρ : (A₂).toAffine.FunctionField ≃+* (A₂).toAffine.FunctionField}
    (h : Lifts q β δ) (hσ : Extends σ β) (hρ : Extends ρ δ)
    (hx : Red (gauss q U).reduction (σ (A₁).toAffine.genericX) (ρ (A₂).toAffine.genericX))
    (hy : Red (gauss q U).reduction (σ (A₁).toAffine.genericY) (ρ (A₂).toAffine.genericY)) :
    Lifts (gauss q U).reduction σ ρ := by
  let D := gauss q U
  have he (f : (v.valuationSubring)[X]) :
      D.At (σ (aeval (A₁).toAffine.genericX (f.map i))) (ρ (aeval (A₂).toAffine.genericX (f.map q.hom))) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [Polynomial.map_add,Polynomial.map_add,map_add,map_add,map_add,map_add]
      exact hf.add hg
    | monomial n a =>
      simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,map_mul,map_pow,aeval_C,aeval_X,hσ,hρ]
      have ht := D.at_scalar (a:=β a.val) ((h.val _).trans_le a.property)
      rw [← h.red _ a.property] at ht
      exact ht.mul (D.at_pow (D.at_iff.mpr hx) _)
  apply D.motion hσ h.val
  intro b
  obtain ⟨p,g,hb⟩ := CoordinateRing.exists_smul_basis_eq b
  rw [← show pair U p g = b from hb]
  change D.At (σ (eval U i _)) (ρ (eval U q.hom _))
  rw [eval_pair,eval_pair,value,value,map_add,map_add,map_mul,map_mul]
  exact (he p).add ((he g).mul (D.at_iff.mpr hy))

theorem gauss_chart : Gauss q A₁ A₂ (gauss q U).reduction :=
  ⟨(gauss q U).prolongation,fun f g => (gauss q U).at_iff.mp (at_pair q U f g),
    chart_motion q U⟩
end

theorem Good.gauss (h : Good q A B) :
    ∃ (u : Valuation A.toAffine.FunctionField Γ) (r : Reduction u B.toAffine.FunctionField),
      Gauss q A B r := by
  obtain ⟨U,hU,rfl,rfl⟩ := h
  exact ⟨_,_,gauss_chart q U⟩

theorem Gauss.x (h : Gauss q A B r) : Red r A.toAffine.genericX B.toAffine.genericX := by
  simpa [value] using h.pair X 0

theorem Gauss.y (h : Gauss q A B r) : Red r A.toAffine.genericY B.toAffine.genericY := by
  simpa [value] using h.pair 0 1

end AWC.Ell
