module

public import AWC.PrimitivePolynomial

/-! # A joint normalisation of the two coefficients in an elliptic coordinate ring -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

namespace Reduction
variable (r : Reduction v S)

theorem scale_poly {a : K} (ha : a ≠ 0) (f : K[X]) (h : ∀ i, v (f.coeff i) ≤ v a) :
    ∃ F : (v.valuationSubring)[X], f = C a * F.map v.valuationSubring.subtype := by
  have hl : C a⁻¹ * f ∈ lifts v.valuationSubring.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hc : v ((C a⁻¹ * f).coeff i) ≤ 1 := by
      rw [coeff_C_mul,map_mul,map_inv₀,inv_mul_le_one₀ (pos_of_ne_zero (v.ne_zero_iff.mpr ha))]
      exact h i
    exact ⟨⟨_,hc⟩,rfl⟩
  obtain ⟨F,hF,_⟩ := exists_natDegree_eq_of_mem_lifts hl
  exact ⟨F,by rw [hF,← mul_assoc,← C_mul,mul_inv_cancel₀ ha,C_1,one_mul]⟩

theorem attained {a : K} (ha : a ≠ 0) {f : K[X]} {F : (v.valuationSubring)[X]}
    (he : f = C a * F.map v.valuationSubring.subtype) {i : ℕ} (hi : f.coeff i = a) :
    F.map r.hom ≠ 0 := by
  have hc : F.coeff i = 1 := by
    apply v.valuationSubring.subtype_injective
    rw [he,coeff_C_mul,coeff_map] at hi
    rw [map_one]
    exact mul_left_cancel₀ ha (hi.trans (mul_one _).symm)
  intro e
  have h := congrArg (fun q : S[X] => q.coeff i) e
  simp [hc] at h

theorem normalize_pair {f g : K[X]} (h : f ≠ 0 ∨ g ≠ 0) :
    ∃ (a : K) (F G : (v.valuationSubring)[X]), a ≠ 0 ∧
      f = C a * F.map v.valuationSubring.subtype ∧
      g = C a * G.map v.valuationSubring.subtype ∧ (F.map r.hom ≠ 0 ∨ G.map r.hom ≠ 0) := by
  classical
  let D := fun p : K[X] => p.support.image p.coeff
  have hm (p : K[X]) (hp : p ≠ 0) : (D p).Nonempty :=
    (Polynomial.support_nonempty.mpr hp).image _
  have hn : (D f ∪ D g).Nonempty := by
    rcases h with h|h
    · exact (hm f h).mono Finset.subset_union_left
    exact (hm g h).mono Finset.subset_union_right
  obtain ⟨a,ha,hmax⟩ := (D f ∪ D g).exists_max_image v hn
  have hz (p : K[X]) (hp : a ∈ D p) : a ≠ 0 := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact mem_support_iff.mp hi
  have hne := (Finset.mem_union.mp ha).elim (hz f) (hz g)
  have hd (p : K[X]) (hp : D p ⊆ D f ∪ D g) (i : ℕ) : v (p.coeff i) ≤ v a := by
    by_cases hi : p.coeff i = 0
    · rw [hi,map_zero]; exact zero_le
    exact hmax _ (hp (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩))
  obtain ⟨F,hF⟩ := scale_poly hne f (hd _ Finset.subset_union_left)
  obtain ⟨G,hG⟩ := scale_poly hne g (hd _ Finset.subset_union_right)
  refine ⟨a,F,G,hne,hF,hG,?_⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    exact Or.inl (r.attained hne hF hi)
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
    exact Or.inr (r.attained hne hG hi)

end Reduction
end AWC.Valued
