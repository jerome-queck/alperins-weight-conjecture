module

public import Block.ClassRing
public import Block.Invariant
public import AWC.Transition

/-! # Weighted genus-one sums as traces -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {R : Type*} [CommRing R] {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]

def moment (n : ℕ) (d : R[G]) : R :=
  letI := Fintype.ofFinite G
  ∑ x : G, ∑ y : G, (d ^ n).coeff (y*x*y⁻¹*x⁻¹)

theorem moment_sum (n : ℕ) (d : R[G]) [Fintype G] :
    moment n d = ∑ x : G, ∑ y : G, (d ^ n).coeff (y*x*y⁻¹*x⁻¹) := by
  unfold moment
  apply Finset.sum_congr (by ext; simp)
  intro x _
  apply Finset.sum_congr (by ext; simp)
  exact fun _ _ => rfl

theorem moment_trace [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (n : ℕ) {d : R[G]} (hd : Central d) :
    moment n d = (Nat.card G : R) * (LinearMap.toMatrixAlgEquiv' (classOp d) ^ n).trace := by
  let _ := Fintype.ofFinite G
  rw [moment_sum,← map_pow,Matrix.trace,weighted_classes]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = (centSize x : R) * LinearMap.toMatrixAlgEquiv' _ (ConjClasses.mk x) _
  rw [mat_apply,← classes_of,classOp_pow hd,← transfer_coeff,coeff_transfer_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [of_apply,coeff_mul_single_apply,mul_one]

theorem push_coeff_ring (e : G ≃* H) (a : R[G]) (b : R[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) :
    mapDomainAlgHom R R e.toMonoidHom a = b := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  conv => lhs; rw [← expansion a,map_sum]
  conv => rhs; rw [← expansion b]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  rw [map_smul,h x]
  simp only [of_apply,mapDomainAlgHom_apply,mapDomain_single]
  rfl

theorem moment_equiv (n : ℕ) (e : G ≃* H) (a : R[G]) (b : R[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) : moment n a = moment n b := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have hp (x : G) : (a^n).coeff x = (b^n).coeff (e x) := by
    let c : R[H] := fromCoeffs (fun y => (a^n).coeff (e.symm y))
    have he := push_coeff_ring e (a^n) c (by intro u; simp [c])
    rw [map_pow,push_coeff_ring e a b h] at he
    rw [he]
    simp [c]
  rw [moment_sum,moment_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  refine Fintype.sum_equiv e.toEquiv _ _ fun y => ?_
  rw [hp,map_mul e,map_mul e,map_mul e,map_inv e,map_inv e]
  rfl

theorem moment_top (n : ℕ) (d : R[G]) : moment n (cut ⊤ d) = moment n d :=
  moment_equiv n Subgroup.topEquiv _ _ fun x => cut_coeff ⊤ d x

end AWC.Block
