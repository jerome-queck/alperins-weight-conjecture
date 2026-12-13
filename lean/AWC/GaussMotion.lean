module

public import AWC.GaussChart
public import AWC.GoodCurve

/-! # A test on the two generic coordinates for compatibility of automorphisms -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate
variable {R S K Γ : Type*} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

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
