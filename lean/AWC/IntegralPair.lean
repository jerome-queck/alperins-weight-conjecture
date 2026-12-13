module

public import AWC.GaussMotion

/-! # Integral Weierstrass expansions at the Gauss valuation -/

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

end AWC.Ell
