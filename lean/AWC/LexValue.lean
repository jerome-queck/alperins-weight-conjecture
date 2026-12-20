-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Localization.FractionRing

/-! # A valuation with a hierarchy of independent large parameters -/

@[expose] public section
noncomputable section
namespace AWC.LexField
open Function MonomialOrder MvPolynomial
open scoped MonomialOrder
variable {I κ : Type*} [LinearOrder I] [WellFoundedGT I] [Field κ]

section
abbrev Values (I : Type*) := WithZero (Multiplicative (Lex (I →₀ ℤ)))

def weight (d : I →₀ ℕ) : Values I :=
  WithZero.exp (toLex (d.mapRange Nat.cast (Nat.cast_zero (R := ℤ))))

omit [LinearOrder I] [WellFoundedGT I] in
@[simp] theorem weight_zero : weight (0 : I →₀ ℕ) = 1 := by simp [weight]

omit [LinearOrder I] [WellFoundedGT I] in
theorem weight_add (d e : I →₀ ℕ) : weight (d+e) = weight d * weight e := by
  unfold weight
  rw [← WithZero.exp_add,← toLex_add]
  congr 2
  apply Finsupp.ext
  intro i
  simp

omit [WellFoundedGT I] in
theorem weight_lt {d e : I →₀ ℕ} : weight d < weight e ↔ toLex d < toLex e := by
  simp only [weight,WithZero.exp_lt_exp,Finsupp.Lex.lt_iff,ofLex_toLex,Finsupp.mapRange_apply,
    Nat.cast_inj,Nat.cast_lt]

theorem weight_le {d e : I →₀ ℕ} : weight d ≤ weight e ↔ d ≼[lex] e := by
  rw [lex_le_iff,← not_lt,← not_lt (a := toLex e),weight_lt]

open Classical in
def size (f : MvPolynomial I κ) : Values I :=
  if f = 0 then 0 else weight (lex.degree f)

theorem size_ne {f : MvPolynomial I κ} (h : f ≠ 0) :
    size f = weight (lex.degree f) := ite_eq_right h

@[simp] theorem size_zero : size (0 : MvPolynomial I κ) = 0 := ite_eq_left rfl

def val (I κ : Type*) [LinearOrder I] [WellFoundedGT I] [Field κ] :
    Valuation (MvPolynomial I κ) (Values I) where
  toFun := size
  map_zero' := size_zero
  map_one' := by rw [size_ne one_ne_zero,degree_one,weight_zero]
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    rw [size_ne (mul_ne_zero hf hg),degree_mul hf hg,weight_add,size_ne hf,size_ne hg]
  map_add_le_max' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases he : f+g = 0
    · rw [he,size_zero];exact zero_le
    rw [size_ne he,size_ne hf,size_ne hg,le_max_iff,weight_le,weight_le,← le_max_iff]
    exact degree_add_le

theorem val_eq {f : MvPolynomial I κ} (h : f ≠ 0) :
    val I κ f = weight (lex.degree f) := size_ne h

theorem val_ne {f : MvPolynomial I κ} (h : f ≠ 0) : val I κ f ≠ 0 := by
  rw [val_eq h,weight]
  exact WithZero.exp_ne_zero

theorem supported (I κ : Type*) [LinearOrder I] [WellFoundedGT I] [Field κ] :
    nonZeroDivisors (MvPolynomial I κ) ≤ (val I κ).supp.primeCompl :=
  fun _ h => val_ne (nonZeroDivisors.ne_zero h)

abbrev Fr (I κ : Type*) [Field κ] := FractionRing (MvPolynomial I κ)

def v (I κ : Type*) [LinearOrder I] [WellFoundedGT I] [Field κ] :
    Valuation (Fr I κ) (Values I) :=
  (val I κ).extendToLocalization (supported I κ) (Fr I κ)

@[simp] theorem v_apply (f : MvPolynomial I κ) :
    v I κ (algebraMap _ (Fr I κ) f) = val I κ f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

end

/-! ## The last residue field of the lexicographic valuation -/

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

/-! ## An isometry test using independent values -/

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
