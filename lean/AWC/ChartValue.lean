module

public import AWC.ChartScale

/-! # Extending a valuation with a specified residue field from a fraction chart -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {K B S E Γ R : Type*} [Field K] [Field B] [Field S] [Field E] [CommRing R]
  [Algebra K B] [Algebra S E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {q : Reduction v S}

namespace Chart
variable (C : Chart q R B E)

theorem size_zero : C.size 0 = 0 := by simpa using C.size_scalar 0
theorem size_one : C.size 1 = 1 := by simpa using C.size_scalar 1

theorem size_mul (x y : B) : C.size (x*y) = C.size x * C.size y := by
  obtain ⟨a,u,s,h₁,hs,hx,ha⟩ := C.factor_size x
  obtain ⟨b,z,t,h₂,ht,hy,hb⟩ := C.factor_size y
  rw [ha,hb,hx,hy,mul_mul_mul_comm,← map_mul,← map_mul]
  exact (h₁.mul h₂).scale (mul_ne_zero hs ht)

theorem size_ne {x : B} (hx : x ≠ 0) : C.size x ≠ 0 := by
  intro h
  have e := C.size_mul x x⁻¹
  rw [mul_inv_cancel₀ hx,C.size_one,h,zero_mul] at e
  exact one_ne_zero e

theorem size_div (x y : B) (hy : y ≠ 0) : C.size (x/y) = C.size x / C.size y := by
  rw [eq_div_iff (C.size_ne hy),← C.size_mul,div_mul_cancel₀ _ hy]

theorem size_add_le {x y : B} (h : C.size x ≤ C.size y) : C.size (x+y) ≤ C.size y := by
  by_cases hy : y = 0
  · rwa [hy,add_zero,← hy]
  have hp := pos_of_ne_zero (C.size_ne hy)
  obtain ⟨t,ht⟩ := has_at (C:=C) (x:=x/y) (by rw [C.size_div _ _ hy,div_le_one₀ hp];exact h)
  have he := (ht.add C.at_one).le
  rw [← div_self hy,← add_div,C.size_div _ _ hy,div_le_one₀ hp] at he
  exact he

def val : Valuation B Γ where
  toFun := C.size
  map_zero' := C.size_zero
  map_one' := C.size_one
  map_mul' := C.size_mul
  map_add_le_max' x y := by
    rcases le_total (C.size x) (C.size y) with h|h
    · exact (C.size_add_le h).trans (le_max_right _ _)
    · rw [add_comm];exact (C.size_add_le h).trans (le_max_left _ _)

def result (x : B) : E := by
  classical
  exact if h : C.size x ≤ 1 then (has_at h).choose else 0

theorem graph {x : B} (h : C.val x ≤ 1) : C.At x (C.result x) := by
  change C.size x ≤ 1 at h
  rw [result,dite_eq_left h]
  exact (has_at h).choose_spec

def reduction : Reduction C.val E where
  red := C.result
  add hx hy := (C.graph (C.val.map_add_le hx hy)).unique ((C.graph hx).add (C.graph hy))
  mul hx hy := ((C.graph hx).mul (C.graph hy)).unique
      (C.graph ((C.graph hx).mul (C.graph hy)).le) |>.symm
  zero hx := (C.graph hx).zero
  one := (C.graph C.at_one.le).unique C.at_one
  onto t := by
    obtain ⟨b,c,hc,rfl⟩ := C.covers t
    have h := (C.at_inc b).div (C.at_inc c) hc
    exact ⟨_,h.le,(C.graph h.le).unique h⟩

theorem prolongation : Prolongation q C.reduction where
  over := C.size_scalar
  restrict _ hx := (C.graph (C.at_scalar hx).le).unique (C.at_scalar hx)

theorem val_inc (a : R) : C.val (C.inc a) ≤ 1 := (C.at_inc a).le

theorem red_inc (a : R) : C.reduction.red (C.inc a) = C.ev a :=
  (C.graph (C.val_inc a)).unique (C.at_inc a)

end Chart
end AWC.Valued
