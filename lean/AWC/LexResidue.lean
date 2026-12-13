module

public import AWC.LexValue

/-! # The last residue field of the lexicographic valuation -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
open scoped MonomialOrder
variable {I κ : Type*} [LinearOrder I] [WellFoundedGT I] [Field κ]


theorem leading {f : MvPolynomial I κ} (hf : f ≠ 0) :
    val I κ (f - lex.leadingTerm f) < val I κ f := by
  by_cases he : f - lex.leadingTerm f = 0
  · rw [he,map_zero];exact pos_of_ne_zero (val_ne hf)
  rw [val_eq he,val_eq hf,weight_lt,← lex_lt_iff,degree_sub_leadingTerm_lt_iff]
  intro hd
  have hh : lex.leadingTerm f = f := by
    rw [leadingTerm,hd]
    exact (eq_C_of_degree_eq_zero hd).symm
  exact he (sub_eq_zero.mpr hh.symm)

theorem val_constant {c : κ} (hc : c ≠ 0) : val I κ (C c) = 1 := by
  rw [val_eq (C_ne_zero.mpr hc),degree_C,weight_zero]

theorem v_constant {c : κ} (hc : c ≠ 0) : v I κ (algebraMap κ (Fr I κ) c) = 1 := by
  rw [IsScalarTower.algebraMap_apply κ (MvPolynomial I κ) (Fr I κ),v_apply]
  exact val_constant hc

theorem leading_ratio {f g : MvPolynomial I κ} (hg : g ≠ 0) (he : val I κ f = val I κ g) :
    ∃ c : κ, val I κ (f-C c * g) < val I κ g := by
  have hf : f ≠ 0 := fun e => val_ne hg (he.symm.trans (e ▸ map_zero _))
  have hd : lex.degree f = lex.degree g := by
    rw [val_eq hf,val_eq hg] at he
    exact lex.toSyn.injective (le_antisymm (weight_le.mp he.le) (weight_le.mp he.ge))
  let c := lex.leadingCoeff f / lex.leadingCoeff g
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero_iff.mpr hf) (leadingCoeff_ne_zero_iff.mpr hg)
  have ht : lex.leadingTerm f = C c * lex.leadingTerm g := by
    rw [leadingTerm,leadingTerm,hd,C_mul_monomial,div_mul_cancel₀ _
      (leadingCoeff_ne_zero_iff.mpr hg)]
  refine ⟨c,?_⟩
  have ha := leading hf
  rw [ht,he] at ha
  have hb : val I κ (C c * (g-lex.leadingTerm g)) < val I κ g := by
    rw [map_mul,val_constant hc,one_mul];exact leading hg
  rw [show f-C c*g = (f-C c*lex.leadingTerm g) - C c*(g-lex.leadingTerm g) by ring]
  exact (val I κ).map_sub_lt ha hb

theorem last_residue (x : Fr I κ) (hx : v I κ x ≤ 1) :
    ∃ c : κ, v I κ (x-algebraMap κ (Fr I κ) c) < 1 := by
  rcases hx.lt_or_eq with h | h
  · exact ⟨0,by rwa [map_zero,sub_zero]⟩
  obtain ⟨f,g,hg,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial I κ) x
  have hg' := nonZeroDivisors.ne_zero hg
  have hn : algebraMap _ (Fr I κ) g ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hg'
  rw [map_div₀,v_apply,v_apply,div_eq_one_iff_eq (val_ne hg')] at h
  obtain ⟨c,hc⟩ := leading_ratio hg' h
  refine ⟨c,?_⟩
  rw [IsScalarTower.algebraMap_apply κ (MvPolynomial I κ) (Fr I κ),div_sub' hn,
    ← map_mul,← map_sub,map_div₀,v_apply,v_apply,div_lt_one₀ (pos_of_ne_zero (val_ne hg'))]
  rw [mul_comm g]
  exact hc

end AWC.LexField
