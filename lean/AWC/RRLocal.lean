-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import Mathlib.Tactic.Linarith

/-! # Local estimates for Riemann–Roch spaces -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-! ## Relaxing a pole bound at one place -/

section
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

end

/-! ## Cancelling a pole against a zero in the same column -/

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

/-! ## Measuring section dimensions over a smaller constant field -/

variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]

/-- Minus twice the Euler characteristic over S. C is the exact constant field. -/
def nu (S C L : Type*) [Field S] [Field C] [Field L] [Algebra S C] [Algebra C L] : ℤ :=
  (finrank S C : ℤ) * (2 * (genus C L : ℤ) - 2)

def sections (S : Type*) [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    (D : Divisor C L) : Submodule S L := (riemannRochSpace D).restrictScalars S

theorem section_dim (S : Type*) [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    (D : Divisor C L) :
    finrank S (sections S D) = finrank S C * Divisor.dim D := by
  rw [Divisor.dim_def,finrank_mul_finrank]
  rfl

theorem finite_sections (S : Type*) [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    [FiniteDimensional S C] (h : IsFunctionField C L) (D : Divisor C L) :
    FiniteDimensional S (sections S D) := by
  let _ := finiteDimensional_riemannRochSpace h D
  exact FiniteDimensional.trans S C (riemannRochSpace D)

def largeEnough (S : Type*) [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    (D : Divisor C L) : Prop :=
  ∀ B : Divisor C L, Divisor.degree D ≤ Divisor.degree B →
    2*(finrank S (sections S B) : ℤ) + nu S C L = 2 * finrank S C * Divisor.degree B

theorem sections_eventual (S : Type*) [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    (h : IsFunctionField C L) (hc : IsIntegrallyClosedIn C L)
    {D : Divisor C L} (hd : 0 < Divisor.degree D) :
    ∃ M : ℕ, ∀ N ≥ M, largeEnough S (N • D) := by
  obtain ⟨m,hm⟩ := exists_forall_dim_eq_degree_add_one_sub_genus h hc
  refine ⟨m.toNat,fun N hN B hB => ?_⟩
  rw [degree_scale] at hB
  have hn : (N : ℤ) ≤ N * Divisor.degree D := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ Divisor.degree D by omega) (Int.natCast_nonneg N)
  rw [section_dim,Nat.cast_mul,hm B (by omega),nu]
  ring

theorem grow_dim {D : Divisor C L} (hl : largeEnough S D) (P : Place C L) (m : ℕ) :
    finrank S (sections S (grow D P m)) =
      finrank S (sections S D) + m*(finrank S C*P.degree) := by
  have h₁ := hl D le_rfl
  have h₂ := hl (grow D P m) (by rw [degree_grow]; exact le_add_of_nonneg_right (by positivity))
  rw [degree_grow] at h₂
  apply (Nat.cast_injective (R := ℤ))
  push_cast
  linarith only [h₁,h₂]

end AWC.Curve
