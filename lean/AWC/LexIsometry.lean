module

public import AWC.LexResidue

/-! # An isometry test using independent values -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
open scoped MonomialOrder
variable {I κ : Type*} [LinearOrder I] [WellFoundedGT I] [Field κ]


theorem val_monomial {d : I →₀ ℕ} {c : κ} (hc : c ≠ 0) :
    val I κ (monomial d c) = weight d := by
  classical
  rw [val_eq (monomial_eq_zero.not.mpr hc),degree_monomial,ite_eq_right hc]

theorem val_variables (f : MvPolynomial I κ →ₐ[κ] MvPolynomial I κ)
    (h : ∀ i, val I κ (f (X i)) = val I κ (X i)) (g : MvPolynomial I κ) :
    val I κ (f g) = val I κ g := by
  classical
  have hm (d : I →₀ ℕ) (c : κ) : val I κ (f (monomial d c)) = val I κ (monomial d c) := by
    rw [monomial_eq,map_mul,show f (C c) = C c from f.commutes c,Finsupp.prod,map_prod,
      map_mul,map_mul,map_prod,map_prod]
    simp only [map_pow,h]
  by_cases hg : g = 0
  · simp [hg]
  let u := fun d => monomial d (g.coeff d)
  have hd : lex.degree g ∈ g.support := mem_support_iff.mpr (leadingCoeff_ne_zero_iff.mpr hg)
  have hs : f g = ∑ d ∈ g.support, f (u d) := by rw [← map_sum];exact congrArg f g.as_sum
  rw [hs,(val I κ).map_sum_eq_of_lt hd,hm,val_monomial (mem_support_iff.mp hd),val_eq hg]
  intro d hd'
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hd'
  rw [hm,hm,val_monomial (mem_support_iff.mp ha),val_monomial (mem_support_iff.mp hd),
    weight_lt,← lex_lt_iff]
  exact lt_of_le_of_ne (le_degree ha) (fun e =>
    hb (Finset.mem_singleton.mpr (lex.toSyn.injective e)))

theorem val_X_lt {i j : I} (h : i < j) : val I κ (X j) < val I κ (X i) := by
  rw [val_eq (X_ne_zero _),val_eq (X_ne_zero _),degree_X,degree_X,weight_lt]
  exact Finsupp.Lex.single_lt_iff.mpr h

theorem one_lt_val_X (i : I) : 1 < val I κ (X i) := by
  rw [val_eq (X_ne_zero _),degree_X,← weight_zero (I := I),weight_lt,Finsupp.Lex.lt_iff]
  refine ⟨i,fun j hj => ?_,by simp⟩
  simp [hj.ne]

end AWC.LexField
