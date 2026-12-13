module

public import AWC.ResiduePolynomial

/-! # Normalizing a polynomial over a valued field without a discrete uniformizer -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

namespace Reduction
variable (r : Reduction v S)

theorem normalize {g : K[X]} (hg : g ≠ 0) :
    ∃ (a : K) (f : (v.valuationSubring)[X]), a ≠ 0 ∧
      g = C a * f.map v.valuationSubring.subtype ∧
      f.natDegree = g.natDegree ∧ f.map r.hom ≠ 0 := by
  classical
  obtain ⟨j,hj,hmax⟩ := g.support.exists_max_image (fun i => v (g.coeff i))
    (Polynomial.support_nonempty.mpr hg)
  let a := g.coeff j
  have ha : a ≠ 0 := mem_support_iff.mp hj
  have hv : v a ≠ 0 := v.ne_zero_iff.mpr ha
  have h (i : ℕ) : v (g.coeff i) ≤ v a := by
    by_cases hi : g.coeff i = 0
    · rw [hi,map_zero];exact zero_le
    exact hmax i (mem_support_iff.mpr hi)
  let p := C a⁻¹ * g
  have hl : p ∈ lifts v.valuationSubring.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hc : v (p.coeff i) ≤ 1 := by
      rw [show p = _ from rfl,coeff_C_mul,map_mul,map_inv₀,inv_mul_le_one₀ (pos_of_ne_zero hv)]
      exact h _
    exact ⟨⟨_,hc⟩,rfl⟩
  obtain ⟨f,hf,hd⟩ := exists_natDegree_eq_of_mem_lifts hl
  refine ⟨a,f,ha,?_,hd.trans (natDegree_C_mul (inv_ne_zero ha)),?_⟩
  · rw [hf,show p = _ from rfl,← mul_assoc,← C_mul,mul_inv_cancel₀ ha,C_1,one_mul]
  · have he : f.coeff j = 1 := by
      apply v.valuationSubring.subtype_injective
      rw [← coeff_map,hf,show p = _ from rfl,coeff_C_mul,map_one]
      exact inv_mul_cancel₀ ha
    intro hz
    have hc := congrArg (fun q : S[X] => q.coeff j) hz
    simp only [coeff_map,he,map_one,coeff_zero] at hc
    exact one_ne_zero hc

end Reduction
end AWC.Valued
