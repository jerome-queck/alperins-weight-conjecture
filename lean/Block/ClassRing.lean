module

public import AWC.Transfer

/-! # The class equation with coefficients in a commutative ring -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

theorem coeff_transfer_sum (a : R[G]) (x : G) :
    (transfer a).coeff x = ∑ y : G, a.coeff (y*x*y⁻¹) := by
  rw [transfer_apply, coeff_sum, Finsupp.finsetSum_apply]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y => ?_
  rw [Equiv.inv_apply, of_apply, of_apply, coeff_mul_single_apply, coeff_single_mul_apply,
    inv_inv, mul_one, one_mul, mul_assoc]

theorem sum_transfer_of (x : G) :
    ∑ y : G, (transfer (of R G x)).coeff y = (Nat.card G : R) := by
  classical
  simp only [transfer_apply, coeff_sum, Finsupp.finsetSum_apply, of_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply, Nat.card_eq_fintype_card]

theorem weighted_classes [Fintype (ConjClasses G)] (v : ConjClasses G → R) :
    (Nat.card G : R) * ∑ i, v i = ∑ x : G, (centSize x : R) * v (ConjClasses.mk x) := by
  symm
  calc
    _ = ∑ x : G, (transfer (liftClasses v)).coeff x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [transfer_coeff, classes_lift]
    _ = _ := by
      rw [liftClasses, extend_apply, map_sum]
      simp only [map_smul, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, sum_transfer_of (R:=R), mul_comm]

theorem centSize_sum (x : G) [DecidablePred (fun y : G => Commute y x)] :
    (centSize x : R) = ∑ y : G, if Commute y x then (1 : R) else 0 := by
  classical
  rw [← transfer_diag (R:=R), coeff_transfer_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [of_apply, coeff_single, Finsupp.single_apply]
  have he : x = y*x*y⁻¹ ↔ Commute y x := eq_comm.trans mul_inv_eq_iff_eq_mul
  simp only [he]

end AWC.Block
