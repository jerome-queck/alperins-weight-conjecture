module

public import AWC.PointEvaluation
public import AWC.CurveFrame

/-! # Sections with one allowed pole and a reduced divisor of zeros -/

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

end AWC.Ell
