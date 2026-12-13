module

public import AWC.Specialize
public import AWC.Attainment

/-! # The eventual dimension formula for sections vanishing over a set of marks -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]

open Filter
variable [FiniteDimensional S C]

theorem pull_positive (hE : IsFunctionField S E) {D : Divisor S E} (hd : 0 < Divisor.degree D) :
    0 < Divisor.degree (Divisor.conorm C L D) := by
  have hp := Divisor.finrank_mul_degree_conorm C L hE D
  have he : 0 < (finrank E L:ℤ) := by exact_mod_cast (finrank_pos (R := E) (M := L))
  exact pos_of_mul_pos_right (hp.symm ▸ mul_pos he hd) (Int.natCast_nonneg _)

omit [FiniteDimensional S C] in
theorem pull_empty (D : Divisor S E) : pull C L D ∅ = Divisor.conorm C L D := by
  have he : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
  rw [pull,he,ofFinset_empty,sub_zero]

theorem growth (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {D : Divisor S E} (hd : 0 < Divisor.degree D)
    (A : Finset (Place S E)) :
    ∀ᶠ n : ℕ in atTop,
      2 * (finrank S (sections S (pull C L (n • D) A)) : ℤ) =
        2*n*Divisor.degree D*finrank E L - nu S C L - 2*reducedDegree S (fibre C L A) := by
  let T := ofFinset (fibre C L A)
  let B := Divisor.conorm C L D
  have hb : 0 < Divisor.degree B := pull_positive hE hd
  obtain ⟨m,hm⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hL hl
  filter_upwards [eventually_ge_atTop (m + Divisor.degree T).toNat] with n hn
  have hi : m ≤ Divisor.degree (pull C L (n • D) A) := by
    have h : (n:ℤ) ≤ n * Divisor.degree B := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ Divisor.degree B by omega)
        (Int.natCast_nonneg n)
    rw [pull,map_nsmul,Divisor.degree_sub,degree_scale]
    change m ≤ n * Divisor.degree B - Divisor.degree T
    omega
  rw [section_dim,Nat.cast_mul,hm _ hi,pull,map_nsmul,Divisor.degree_sub,degree_scale,nu,
    reducedDegree]
  have h := Divisor.finrank_mul_degree_conorm C L hE D
  linarith only [congrArg (fun z : ℤ => z*(n:ℤ)) h]

theorem growth_plain (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {D : Divisor S E} (hd : 0 < Divisor.degree D) :
    ∀ᶠ n : ℕ in atTop,
      2 * (finrank S (sections S (n • Divisor.conorm C L D)) : ℤ) =
        2*n*Divisor.degree D*finrank E L - nu S C L := by
  filter_upwards [growth hE hL hl hd ∅] with n hn
  have he : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
  rw [pull_empty,map_nsmul] at hn
  simpa only [he,reducedDegree,ofFinset_empty,map_zero,mul_zero,
    sub_zero] using hn

end AWC.Curve
