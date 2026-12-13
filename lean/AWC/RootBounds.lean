module

public import AWC.ReduceSums
public import AWC.ReducedFibre

/-!
# Pole and vanishing bounds from the orbit equation

The k-th coefficient is allowed k times the pole divisor but loses the
reduced marked divisor only once. Dividing by the leading term tests
both bounds in a single order estimate.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]

open WeilDivisor

theorem root_order {d v w δ : ℤ} {k : ℕ} (hk : k ≠ 0)
    (hd : δ = 0 ∨ δ = 1) (hv : v < -(d-δ)) (hw : -((k:ℤ)*d-δ) ≤ w) :
    1 ≤ w + k*(-v) := by
  have hp : (1:ℤ) ≤ k := by omega
  have ht : v ≤ -(d-δ)-1 := by omega
  rcases hd with rfl | rfl <;> linarith only [hp,hw,
    mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg k)]

theorem root_filtration (D : Divisor C L) (A : Finset (Place C L)) (P : Place C L)
    {x b : L} (hx : x ≠ 0) (hv : P.ord x < -(D - ofFinset A).coeff P)
    {k : ℕ} (hk : k ≠ 0) (hb : b ∈ riemannRochSpace (k • D - ofFinset A)) :
    b * (-x⁻¹)^k ∈ P.filtration 1 := by
  classical
  by_cases hz : b = 0
  · rw [hz,zero_mul]; exact Submodule.zero_mem _
  have hh := (mem_riemannRochSpace_iff_neg_le_ord hz).mp hb P
  rw [coeff_sub] at hv
  rw [coeff_sub,coeff_nsmul] at hh
  have hp := pow_ne_zero k (neg_ne_zero.mpr (inv_ne_zero hx))
  rw [P.mem_filtration_iff_le_ord (mul_ne_zero hz hp),P.ord_mul hz hp,P.ord_pow,P.ord_neg,
    P.ord_inv]
  apply root_order hk _ hv hh
  rw [coeff_ofFinset]; split <;> simp

theorem root_space {G : Type*} [Fintype G] (D : Divisor C L) (A : Finset (Place C L))
    {z : G → L} {x : L} (hi : ∃ i, z i = x)
    (h : ∀ k ∈ lowerTerms G, sym z k ∈ riemannRochSpace (k • D - ofFinset A)) :
    x ∈ riemannRochSpace (D - ofFinset A) := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hx).mpr
  intro P
  by_contra! hv
  have hz : (-1 : L) ∈ P.filtration 1 := by
    rw [← sym_root z hx hi]
    exact Submodule.sum_mem _ fun k hk =>
      root_filtration D A P hx hv (Finset.mem_erase.mp hk).1 (h k hk)
  rw [P.mem_filtration_iff_le_ord (neg_ne_zero.mpr one_ne_zero),P.ord_neg,P.ord_one] at hz
  omega

end AWC.Curve
