module

public import AWC.Transition

/-! # Integral matrix for the sum of commutators -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

section
variable {R : Type*} [CommRing R]

def commSum (R G : Type*) [CommRing R] [Group G] [Finite G] : R[G] :=
  letI := Fintype.ofFinite G
  ∑ g : G, transfer (of R G g) * of R G g⁻¹

theorem commSum_eq [Fintype G] :
    commSum R G = ∑ g : G, transfer (of R G g) * of R G g⁻¹ := by
  unfold commSum
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem commSum_central : Central (commSum R G) := by
  let _ := Fintype.ofFinite G
  intro a
  induction a using on_basis with
  | z => simp
  | add a b ha hb => rw [mul_add,add_mul,ha,hb]
  | smul c a ha => rw [mul_smul_comm,smul_mul_assoc,ha]
  | basis h =>
    rw [commSum_eq,Finset.sum_mul,Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj h).symm.toEquiv _ _ fun g => ?_
    have he : transfer (of R G ((MulAut.conj h).symm g)) = transfer (of R G g) := by
      rw [MulAut.conj_symm_apply,map_mul,transfer_cyclic,← map_mul,mul_inv_cancel_left]
    change _ = of R G h * (transfer (of R G ((MulAut.conj h).symm g)) * _)
    rw [he,← mul_assoc (of R G h),← transfer_central,mul_assoc,mul_assoc,← map_mul,← map_mul]
    exact congrArg (fun x => transfer (of R G g) * of R G x)
      (show g⁻¹ * h = h * (h⁻¹*g*h)⁻¹ by group)

theorem comm_step [Fintype G] (y : G) :
    classOp (commSum R G) (basisVec R (ConjClasses.mk y)) =
      ∑ g : G, ∑ h : G, basisVec R (ConjClasses.mk (h*g*h⁻¹*g⁻¹*y)) := by
  rw [← classes_of,classOp_of commSum_central,commSum_eq,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [transfer_apply,Finset.sum_mul,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun h _ => by simp only [← map_mul,classes_of]

variable [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]

def integral (G : Type u) [Group G] [Finite G] [Fintype (ConjClasses G)]
    [DecidableEq (ConjClasses G)] : Matrix (ConjClasses G) (ConjClasses G) ℤ :=
  LinearMap.toMatrixAlgEquiv' (classOp (commSum ℤ G))

theorem reduce_integral :
    red R (integral G) = LinearMap.toMatrixAlgEquiv' (classOp (commSum R G)) := by
  let _ := Fintype.ofFinite G
  ext i j
  obtain ⟨y,rfl⟩ := j.exists_rep
  change ((LinearMap.toMatrixAlgEquiv' (classOp (commSum ℤ G)) i (ConjClasses.mk y) : ℤ) : R) = _
  rw [mat_apply,mat_apply,comm_step,comm_step]
  simp only [Finset.sum_apply,Int.cast_sum,basisVec_cast]

end
end AWC.Ordinary
