module

public import AWC.RRLocal
public import Mathlib.Tactic.Linarith

/-! # Cancelling a pole against a zero in the same column -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]


theorem cancel_order {Q a r : ℕ} {v w : ℤ}
    (hv : -((a*r/Q : ℕ) : ℤ) ≤ v) (hw : (r : ℤ) ≤ w) :
    0 ≤ Q*v + a*w := by
  have h : (Q:ℤ)*((a*r/Q : ℕ) : ℤ) ≤ a*r := by exact_mod_cast Nat.mul_div_le (a*r) Q
  linarith only [h,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℤ) Q),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℤ) a)]

theorem away_order {Q a N : ℕ} {v w d : ℤ} (ha : a ≤ Q) (hd : 0 ≤ d)
    (hv : -((N:ℤ)*d) ≤ v) (hw : -d ≤ w) :
    -(((N+1)*Q : ℕ) : ℤ) * d ≤ Q*v + a*w := by
  push_cast
  have he : (a:ℤ) ≤ Q := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℤ) Q),
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℤ) a),mul_le_mul_of_nonneg_right he hd]

theorem power_mul_rr {Q a r N : ℕ} {D : Divisor C L} {P : Place C L} {y u : L}
    (hq : 0 < Q) (ha : a ≤ Q) (hd : ∀ R, 0 ≤ D.coeff R) (hp : D.coeff P = 0)
    (hy : y ∈ riemannRochSpace (grow (N • D) P (a*r/Q))) (hu : u ∈ riemannRochSpace D)
    (hu₀ : u ≠ 0) (hr : (r : ℤ) ≤ P.ord u) :
    y^Q * u^a ∈ riemannRochSpace (((N+1)*Q) • D) := by
  by_cases hy₀ : y = 0
  · rw [hy₀,zero_pow hq.ne',zero_mul]
    exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord
    (mul_ne_zero (pow_ne_zero _ hy₀) (pow_ne_zero _ hu₀))).mpr
  intro R
  have hv := (mem_riemannRochSpace_iff_neg_le_ord hy₀).mp hy R
  rw [WeilDivisor.coeff_nsmul,← neg_mul, R.ord_mul (pow_ne_zero _ hy₀) (pow_ne_zero _ hu₀),
    R.ord_pow,R.ord_pow]
  by_cases he : R = P
  · subst R
    rw [hp,mul_zero]
    rw [grow,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,hp,mul_zero,zero_add,
      WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_self,mul_one] at hv
    exact cancel_order hv hr
  rw [grow_away he,WeilDivisor.coeff_nsmul] at hv
  exact away_order ha (hd R) hv ((mem_riemannRochSpace_iff_neg_le_ord hu₀).mp hu R)

end AWC.Curve
