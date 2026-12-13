module

public import AWC.CommutatorAction
public import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Zero generalized eigenspace of the commutator sum in characteristic p -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
variable [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime] [hc : CharP k p]
include hp hc

theorem comm_kernel :
    (classOp (commSum k G)).maxGenEigenspace 0 = ker projTr := by
  ext v
  rw [Module.End.mem_maxGenEigenspace,zero_smul,sub_zero,LinearMap.mem_ker]
  constructor
  · rintro ⟨n,hn⟩
    ext X
    have h := comm_traces_classes X.val v n
    rw [hn,map_zero,map_zero,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (pow_ne_zero _ ((factor_ne _).mpr X.property)))
  intro hv
  let w := (1 - pSum p k G)^(p^2)
  have hz : ∀ X, act X (commSum k G * w) = 0 := by
    intro X
    rw [map_mul,comm_action]
    by_cases hx : X ∈ ProjectiveClasses k G
    · simp only [w,map_pow,map_sub,map_one,pSum_projective (p:=p) X hx,sub_self,
        zero_pow (pow_pos hp.out.pos 2).ne',mul_zero]
    · rw [not_ne_iff.mp (mt (factor_ne X).mp hx),zero_pow (by decide : (2:ℕ) ≠ 0),
        zero_smul,zero_mul]
  obtain ⟨n,hn⟩ := radical_nilpotence k G
  have zero := hn _ hz
  rw [(show Commute (commSum k G) w from commSum_central _).mul_pow] at zero
  have hw (m : ℕ) : classes (w^m * liftClasses v) = v := by
    induction m with
    | zero => rw [pow_zero,one_mul,classes_lift]
    | succ m ih =>
      rw [pow_succ',mul_assoc,← classOp_of
        (show Central w from (central_one.sub pSum_central).pow _),ih]
      change classes (w * liftClasses v) = v
      rw [← U_pow,classes_lift,U_fixes_ker (p:=p) v hv]
  refine ⟨n,?_⟩
  conv_lhs => rw [← hw n,classOp_pow commSum_central,← mul_assoc,zero,zero_mul,map_zero]

theorem comm_rank :
    (classOp (commSum k G)).charpoly.natTrailingDegree + z k G = Nat.card (ConjClasses G) := by
  rw [← LinearMap.finrank_maxGenEigenspace_zero_eq,comm_kernel (p:=p),← U_range (p:=p),U_rank]

end AWC.Ordinary
