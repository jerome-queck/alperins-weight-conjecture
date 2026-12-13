module

public import AWC.RRSize

/-! # Uniform pole attainment on sufficiently large multiples -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]

open WeilDivisor

theorem place_degree_pos (hf : IsFunctionField C L) (P : Place C L) : 0 < P.degree := by
  let _ := P.finiteDimensional_residueField hf
  rw [Place.degree_eq_finrank]
  exact finrank_pos (R := C) (M := P.ResidueField)

def Attained (D : Divisor C L) : Prop :=
  ∀ P : Place C L, ∃ y ∈ riemannRochSpace D, y ≠ 0 ∧ P.ord y = -D.coeff P

theorem attained_eventual (hf : IsFunctionField C L) (hc : IsIntegrallyClosedIn C L)
    {D : Divisor C L} (hd : 0 ≤ D) (hp : 0 < Divisor.degree D) :
    ∃ M : ℕ, ∀ n ≥ M, Attained (n • D) := by
  obtain ⟨m,hm⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hf hc
  refine ⟨m.toNat+1,fun n hn P => ?_⟩
  by_cases h : D.coeff P = 0
  · refine ⟨1,one_mem_riemannRochSpace_iff.mpr (nsmul_nonneg hd n),one_ne_zero,?_⟩
    rw [P.ord_one,coeff_nsmul,h,mul_zero,neg_zero]
  have he := Divisor.degree_le_degree_of_coeff_ne_zero hd h
  have hl : m ≤ Divisor.degree (n • D - ofPoint P) := by
    rw [Divisor.degree_sub,Divisor.degree_ofPoint,degree_scale]
    have hu : (n:ℤ)-1 ≤ ((n:ℤ)-1) * Divisor.degree D := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ Divisor.degree D by omega)
        (show (0:ℤ) ≤ n-1 by omega)
    have : m ≤ (n:ℤ)-1 := by omega
    linarith
  have hp' := place_degree_pos hf P
  have hh := hm (n • D - ofPoint P) hl
  rw [Divisor.degree_sub,Divisor.degree_ofPoint] at hl hh
  have hm' := hm (n • D) (by omega)
  have hnle : ¬ riemannRochSpace (n • D) ≤ riemannRochSpace (n • D - ofPoint P) := by
    intro hle
    let _ := finiteDimensional_riemannRochSpace hf (n • D - ofPoint P)
    have he' : (n • D).dim ≤ (n • D - ofPoint P).dim := by
      rw [Divisor.dim_def,Divisor.dim_def]; exact Submodule.finrank_mono hle
    omega
  obtain ⟨y,hy,hno⟩ := Set.not_subset.mp hnle
  refine ⟨y,hy,?_,Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hy hno⟩
  rintro rfl
  exact hno (Submodule.zero_mem _)

theorem Attained.mult {D : Divisor C L} (h : Attained D) (x : L)
    (hm : ∀ y ∈ riemannRochSpace D, x*y ∈ riemannRochSpace (D+D)) :
    x ∈ riemannRochSpace D := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hx).mpr
  intro P
  obtain ⟨y,hy,h₀,he⟩ := h P
  have ht := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hx h₀)).mp (hm y hy) P
  rw [coeff_add,P.ord_mul hx h₀,he] at ht
  omega

end AWC.Curve
