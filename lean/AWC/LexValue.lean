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

end AWC.LexField
