module

public import Block.Product

/-! # Four exchanges give a weighted genus-one count -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [CommRing R] [Fintype G] {p n r : ℕ}

theorem cross_coefficient (w : G) :
    ((of R (Double G) (first w) * turns R G ^ 4).coeff 1) =
      ∑ _b : G, ∑ x : G, ∑ y : G, if w*x = y*x*y⁻¹ then (1 : R) else 0 := by
  rw [show turns R G ^ 4 = turns R G * turns R G * turns R G * turns R G by
    rw [show 4 = 3+1 from rfl,pow_succ,pow_succ,pow_two]]
  simp only [mul_assoc,turns,Finset.sum_mul]
  simp only [Finset.mul_sum,← mul_assoc,coeff_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro x
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro y
  simp only [← map_mul]
  simp only [of_apply,coeff_single,Finsupp.single_apply]
  change _ = ∑ d : G, if crossing w (x*b) b (y*b) d = 1 then (1 : R) else 0
  simp only [crossing_iff,ite_and]
  rw [Fintype.sum_ite_eq']

theorem reduces_to_moment (w : R[G]) :
    (left w ^ n * turns R G ^ 4).coeff 1 = (Nat.card G : R) * moment n w := by
  rw [left,embed,← map_pow]
  change (embed (w^n) first * _).coeff _ = _
  rw [embed_sum,Finset.sum_mul,coeff_sum,Finsupp.finsetSum_apply]
  simp only [smul_mul_assoc,coeff_smul,Finsupp.smul_apply,smul_eq_mul,
    cross_coefficient,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    moment_sum]
  apply congrArg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← eq_mul_inv_iff_mul_eq,mul_ite,mul_one,mul_zero]
  rw [Fintype.sum_ite_eq']

end AWC.Block.Marked
