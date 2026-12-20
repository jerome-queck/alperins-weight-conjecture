-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import AWC.RankReduction
public import TauCeti.RingTheory.Valuation.Root.Monic
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Monic equations and their reduction -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

section
section
namespace Reduction
variable (r : Reduction v S)

def hom : v.valuationSubring →+* S where
  toFun x := r.red x.val
  map_zero' := r.at_zero
  map_one' := r.one
  map_mul' x y := r.mul x.property y.property
  map_add' x y := r.add x.property y.property

theorem hom_surjective : Surjective r.hom := by
  intro b
  obtain ⟨a,ha,he⟩ := r.onto b
  exact ⟨⟨a,ha⟩,he⟩

theorem lift_monic {g : S[X]} (hg : g.Monic) :
    ∃ f : (v.valuationSubring)[X], f.map r.hom = g ∧ f.natDegree = g.natDegree ∧ f.Monic :=
  lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr
    (fun _ => r.hom_surjective _)) hg

theorem splits_integer [IsAlgClosed K] {f : (v.valuationSubring)[X]} (hf : f.Monic) :
    f.Splits := by
  let i := v.valuationSubring.subtype
  apply Splits.of_splits_map_of_injective v.valuationSubring.subtype_injective (IsAlgClosed.splits _)
  intro x hx
  have he : v x ≤ 1 := by
    apply v.le_one_of_root_monic (hf.map i)
    · intro j _
      rw [coeff_map]
      exact (f.coeff j).property
    · exact (mem_roots (hf.map i).ne_zero).mp hx
  exact ⟨⟨x,he⟩,rfl⟩

theorem lift_root [IsAlgClosed K] {f : (v.valuationSubring)[X]} (hf : f.Monic)
    {b : S} (hb : (f.map r.hom).IsRoot b) :
    ∃ a : v.valuationSubring, f.IsRoot a ∧ r.hom a = b := by
  rw [← mem_roots (hf.map r.hom).ne_zero,(splits_integer hf).roots_map_of_ne_zero
    (hf.map r.hom).ne_zero,Multiset.mem_map] at hb
  obtain ⟨a,ha,e⟩ := hb
  exact ⟨a,(mem_roots hf.ne_zero).mp ha,e⟩

include r in
theorem algClosed [IsAlgClosed K] : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro g hm hi
  obtain ⟨f,hf,_,hm'⟩ := r.lift_monic hm
  have h : g.Splits := hf ▸ (splits_integer hm').map r.hom
  exact h.exists_eval_eq_zero (degree_pos_of_irreducible hi).ne'

end Reduction

end

/-! ## Normalizing a polynomial over a valued field without a discrete uniformizer -/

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

end

/-! ## A joint normalisation of the two coefficients in an elliptic coordinate ring -/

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
