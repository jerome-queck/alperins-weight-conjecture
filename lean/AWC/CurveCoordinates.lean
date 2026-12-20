-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PointEvaluation
public import AWC.CurveFrame
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank

/-! # Coordinates on a genus-one curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell

/-! ## Sections with one allowed pole and a reduced divisor of zeros -/

section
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

theorem mem_vanishing {M : Divisor K D} {T : Finset (Place K D)}
    (h : ∀ P ∈ T, M.coeff P = 0) {x : D} :
    x ∈ riemannRochSpace (M - ofFinset T) ↔
      x ∈ riemannRochSpace M ∧ ∀ P ∈ T, P.valuation x < 1 := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_riemannRochSpace_iff_neg_le_ord hx,mem_riemannRochSpace_iff_neg_le_ord hx]
  simp only [coeff_sub,coeff_ofFinset,Place.valuation_lt_one_iff_ord_pos _ hx]
  constructor
  · intro hv
    constructor
    · intro P
      specialize hv P
      split at hv <;> omega
    · intro P hp
      specialize hv P
      rw [ite_eq_left hp,h P hp] at hv
      omega
  rintro ⟨hu,hv⟩ P
  by_cases hp : P ∈ T
  · rw [ite_eq_left hp,h P hp]
    specialize hv P hp
    omega
  rw [ite_eq_right hp,sub_zero]
  exact hu P

abbrev origin (W : WeierstrassCurve K) [W.IsElliptic] : Divisor K W.toAffine.FunctionField :=
  ofPoint (Place.infinity W.toAffine)

theorem origin_zero (n : ℕ) {P : A.toAffine.Point} (hp : P ≠ 0) :
    (n • origin A).coeff (place P) = 0 := by
  have hn : place P ≠ Place.infinity A.toAffine := by
    intro e
    apply hp;apply place_inj
    rw [e,place,Affine.Point.zero_def,Affine.coe_pointEquivDegreeOnePlace_zero]
  rw [coeff_nsmul,origin,coeff_ofPoint_of_ne hn,mul_zero]

theorem at_infinity {n : ℕ} {x : A.toAffine.FunctionField} :
    x ∈ riemannRochSpace (n • origin A) ↔
      ∃ f g : K[X], 2 * f.natDegree ≤ n ∧ (g = 0 ∨ 2 * g.natDegree + 3 ≤ n) ∧
        value A f g = x := by
  rw [← natCast_zsmul,origin,Affine.mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff]
  simp only [value,Affine.genericY_def,Affine.algebraMap_eq_aeval_genericX]

theorem Gauss.infinity (h : Gauss q A B r) {n : ℕ} {x : A.toAffine.FunctionField}
    (hx : x ∈ riemannRochSpace (n • origin A)) (hv : u x ≤ 1) :
    (r.red x ∈ riemannRochSpace (n • origin B)) ∧
    ∃ F G : (v.valuationSubring)[X],
      value A (F.map v.valuationSubring.subtype) (G.map v.valuationSubring.subtype) = x ∧
      value B (F.map q.hom) (G.map q.hom) = r.red x := by
  obtain ⟨f,g,hf,hg,rfl⟩ := at_infinity.mp hx
  obtain ⟨F,G,rfl,rfl⟩ := h.integral hv
  have he := (h.pair F G).2.symm
  refine ⟨at_infinity.mpr ⟨_,_,?_,?_,he⟩,F,G,rfl,he⟩
  · rw [natDegree_map_eq_of_injective v.valuationSubring.subtype_injective] at hf
    exact (Nat.mul_le_mul_left 2 (natDegree_map_le (f:=q.hom) (p:=F))).trans hf
  rcases hg with hg|hg
  · left
    have hz := (Polynomial.map_eq_zero_iff v.valuationSubring.subtype_injective).mp hg
    rw [hz,Polynomial.map_zero]
  right
  rw [natDegree_map_eq_of_injective v.valuationSubring.subtype_injective] at hg
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natDegree_map_le (f:=q.hom) (p:=G))) 3).trans hg

end

/-! ## All the specialization tests on the base genus-one curve -/

section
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

variable [DecidableEq K] [DecidableEq S]

def Matches (s : Special q A B) (T : Finset (Place K A.toAffine.FunctionField))
    (U : Finset (Place S B.toAffine.FunctionField)) : Prop :=
  (∀ V ∈ T, ∃ P, s.hom P ≠ 0 ∧ place P = V) ∧
    (∀ V ∈ U, ∃ P, s.hom P ≠ 0 ∧ place P ∈ T ∧ place (s.hom P) = V)

variable {s : Special q A B}
    {T : Finset (Place K A.toAffine.FunctionField)} {U : Finset (Place S B.toAffine.FunctionField)}

theorem Matches.carries (h : Matches s T U) (g : Gauss q A B r) :
    Carries r (origin A) (origin B) T U := by
  apply Filter.Eventually.of_forall
  intro n j _ x hx hv
  rw [smul_smul,mem_vanishing (M:=(j*n) • origin A) (T:=T) (by
    intro V hV
    obtain ⟨P,hp,rfl⟩ := h.1 _ hV
    exact origin_zero _ (s.nonzero.mp hp).1)] at hx
  rw [smul_smul,mem_vanishing (M:=(j*n) • origin B) (T:=U) (by
    intro V hV
    obtain ⟨P,hp,_,rfl⟩ := h.2 _ hV
    exact origin_zero _ hp)]
  obtain ⟨hb,F,G,he,he'⟩ := g.infinity hx.1 hv
  refine ⟨hb,?_⟩
  intro V hV
  obtain ⟨P,hp,ht,rfl⟩ := h.2 _ hV
  rw [← he']
  exact s.vanishes hp F G (he.symm ▸ hx.2 _ ht)

theorem Matches.labels {I : Type} [Fintype I] {P : I → A.toAffine.Point}
    {Q : I → B.toAffine.Point} (he : ∀ i, s.hom (P i) = Q i) (hn : ∀ i, Q i ≠ 0) :
    Matches s (Curve.labels (place ∘ P)) (Curve.labels (place ∘ Q)) := by
  constructor
  · intro V hV
    obtain ⟨i,rfl⟩ := mem_labels.mp hV
    exact ⟨P i,by rw [he]; exact hn i,rfl⟩
  intro V hV
  obtain ⟨i,rfl⟩ := mem_labels.mp hV
  exact ⟨P i,by rw [he]; exact hn i,mem_labels.mpr ⟨i,rfl⟩,congrArg _ (he i)⟩

theorem Matches.single {P : A.toAffine.Point} {Q : B.toAffine.Point}
    (he : s.hom P = Q) (hn : Q ≠ 0) : Matches s {place P} {place Q} := by
  subst Q
  exact ⟨fun V hV => ⟨P,hn,(Finset.mem_singleton.mp hV).symm⟩,
    fun V hV => ⟨P,hn,Finset.mem_singleton_self _,(Finset.mem_singleton.mp hV).symm⟩⟩

theorem Matches.erase (h : Matches s T U) {P : A.toAffine.Point} {Q : B.toAffine.Point}
    (he : s.hom P = Q) : Matches s (unmark T (place P)) (unmark U (place Q)) := by
  classical
  refine ⟨fun V hV => h.1 V (Finset.mem_erase.mp hV).2,?_⟩
  intro V hV
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hV
  obtain ⟨Z,hz,ht,rfl⟩ := h.2 V hm
  refine ⟨Z,hz,Finset.mem_erase.mpr ⟨?_,ht⟩,rfl⟩
  intro h'
  rw [place_inj h',he] at hne
  exact hne rfl

theorem Gauss.frame (g : Gauss q A B r) (c : Complete v) (s : Special q A B) :
    Frame q r (origin A) (origin B) := by
  have h : Matches s ∅ ∅ := by simp [Matches]
  refine ⟨g.over,A.toAffine.isFunctionField,B.toAffine.isFunctionField,ofPoint_nonneg _,
    ofPoint_nonneg _,?_,?_,h.carries g,c.onto,c.root,c.spherical⟩ <;>
    simp [origin,Divisor.degree_ofPoint,Place.degree_infinity]

end

/-! ## A separating coordinate of degree two, and its values at the marks -/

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
