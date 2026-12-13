module

public import AWC.RRLocal

/-! # Measuring section dimensions over a smaller constant field -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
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
