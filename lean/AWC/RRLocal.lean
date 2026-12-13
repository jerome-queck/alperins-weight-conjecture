module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-! # Relaxing a pole bound at one place -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]


def regularAt (P : Place C L) : Submodule C L where
  carrier := P.integers
  zero_mem' := P.integers.zero_mem
  add_mem' := fun hx hy => P.integers.add_mem _ _ hx hy
  smul_mem' c x hx := by
    rw [Algebra.smul_def]
    exact P.integers.mul_mem _ _ (P.algebraMap_mem_integers c) hx

def grow (D : Divisor C L) (P : Place C L) (m : ℕ) := D + m • WeilDivisor.ofPoint P

variable {P R : Place C L} {D : Divisor C L} {m : ℕ}

theorem grow_le (D : Divisor C L) (P : Place C L) (m : ℕ) :
    riemannRochSpace D ≤ riemannRochSpace (grow D P m) :=
  riemannRochSpace_mono (le_add_of_nonneg_right (nsmul_nonneg (WeilDivisor.ofPoint_nonneg P) _))

theorem grow_away (h : R ≠ P) :
    (grow D P m).coeff R = D.coeff R := by
  rw [grow,WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_ofPoint_of_ne h,
    mul_zero,add_zero]

theorem rr_regular (h : D.coeff P = 0) : riemannRochSpace D ≤ regularAt P := by
  intro z hz
  by_cases he : z = 0
  · rw [he]; exact Submodule.zero_mem _
  apply P.mem_integers_iff_ord_nonneg.mpr
  simpa only [h,neg_zero] using (mem_riemannRochSpace_iff_neg_le_ord he).mp hz P

theorem grow_meet (h : D.coeff P = 0) :
    riemannRochSpace (grow D P m) ⊓ regularAt P ≤ riemannRochSpace D := by
  rintro z ⟨hz,he⟩
  by_cases h₀ : z = 0
  · rw [h₀]; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord h₀).mpr
  intro R
  by_cases hr : R = P
  · rw [hr,h,neg_zero]
    exact P.mem_integers_iff_ord_nonneg.mp he
  rw [← grow_away (m := m) hr]
  exact (mem_riemannRochSpace_iff_neg_le_ord h₀).mp hz R

theorem degree_scale (D : Divisor C L) (m : ℕ) :
    Divisor.degree (m • D) = m * Divisor.degree D := by
  simpa only [natCast_zsmul] using Divisor.degree_zsmul (m : ℤ) D

theorem degree_grow (D : Divisor C L) (P : Place C L) (m : ℕ) :
    Divisor.degree (grow D P m) = Divisor.degree D + m*P.degree := by
  rw [grow,Divisor.degree_add,degree_scale,Divisor.degree_ofPoint]

end AWC.Curve
