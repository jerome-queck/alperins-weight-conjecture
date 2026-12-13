module

public import AWC.Contract
public import AWC.IntegralCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-! # An unramified fibre of the x-coordinate and unique lifting of the ordinate -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

def Simple {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) : Prop :=
  2*y + W.a₁*x + W.a₃ ≠ 0

theorem simple_exists [IsAlgClosed S] (W : WeierstrassCurve S) [W.IsElliptic] :
    ∃ a b : S, W.toAffine.Equation a b ∧ Simple W a b := by
  have hn : W.Ψ₂Sq ≠ 0 := by
    rw [← ΨSq_two]
    exact ΨSq_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero two_ne_zero
  by_contra! h
  apply hn
  apply Polynomial.funext
  intro a
  obtain ⟨b,hb⟩ := W.toAffine.exists_point_on_curve a
  have he := not_ne_iff.mp (h a b hb)
  rw [← evalEval_ψ₂_sq W hb,ψ₂,Affine.evalEval_polynomialY,he,zero_pow two_ne_zero,eval_zero]

theorem Simple.map {W : WeierstrassCurve K} {x y : K} (h : Simple W x y)
    (f : K →+* S) : Simple (W.map f) (f x) (f y) := by
  simpa only [Simple,map_add,map_mul,map_ofNat,map_a₁,map_a₃] using
    (map_ne_zero_iff f f.injective).mpr h

variable {W : WeierstrassCurve v.valuationSubring} {x y z : v.valuationSubring}

theorem unique_y (hy : W.toAffine.Equation x y) (hz : W.toAffine.Equation x z)
    (hs : Simple (W.map r.hom) (r.hom x) (r.hom y)) (he : r.hom y = r.hom z) : y = z := by
  have hm : (y-z)*(y+z+W.a₁*x+W.a₃) = 0 := by
    rw [Affine.equation_iff] at hy hz
    linear_combination hy - hz
  rcases mul_eq_zero.mp hm with h|h
  · exact sub_eq_zero.mp h
  apply (hs _).elim
  rw [two_mul,map_a₁,map_a₃]
  simpa only [map_add,map_mul,← he,_root_.map_zero] using congrArg r.hom h

theorem lift_simple (hv : Spherical v) (x : v.valuationSubring) {b : S}
    (h : (W.map r.hom).toAffine.Equation (r.hom x) b)
    (hs : Simple (W.map r.hom) (r.hom x) b) :
    ∃ y : v.valuationSubring, W.toAffine.Equation x y ∧ r.hom y = b := by
  obtain ⟨z,rfl⟩ := r.hom_surjective b
  let d := 2*z+W.a₁*x+W.a₃
  let c := W.toAffine.polynomial.evalEval x z
  have hd : r.hom d ≠ 0 := by simpa only [Simple,map_a₁,map_a₃,d,map_add,map_mul,map_ofNat] using hs
  have hc : r.hom c = 0 := by
    rw [Affine.Equation,Affine.map_polynomial,map_mapRingHom_evalEval] at h
    exact h
  obtain ⟨t,ht,he⟩ := Reduction.solve_quadratic hv (map_one v).le
    (Reduction.unit (s:=r) d.property hd) ((r.zero c.property).mp hc)
  let u : v.valuationSubring := ⟨t,ht.le⟩
  have hu : u^2 + d*u+c = 0 := by
    apply v.valuationSubring.subtype_injective
    rw [_root_.map_zero,map_add,map_add,map_mul,map_pow]
    rw [one_mul] at he
    exact he
  refine ⟨z+u,?_,by rw [map_add,show r.hom u = 0 from (r.zero ht.le).mpr ht,add_zero]⟩
  rw [Affine.equation_iff']
  unfold c d at hu
  rw [Affine.evalEval_polynomial] at hu
  linear_combination hu

end AWC.Ell
