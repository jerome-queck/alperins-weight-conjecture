module

public import AWC.Cocenter
public import AWC.Lift

/-!
# The integral transition matrix

A step multiplies a class representative on the left by a nonidentity
p-element, with weight -1. Reduction to any field of characteristic p
recovers the operator U. Thus its trace at length p^(s+2) determines the
number of projective simples modulo p^(s+1).
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u

abbrev Branch (p : ℕ) (G : Type*) [Group G] := {x : G // PElem p x ∧ x ≠ 1}

variable {p : ℕ} {R G : Type*} [CommRing R] [Group G] [Finite G]

theorem branch_sum [Fintype (Branch p G)] :
    1 - pSum p R G = ∑ u : Branch p G, -(of R G u.val) := by
  classical
  ext x
  rw [coeff_sub, Finsupp.sub_apply, coeff_sum, Finsupp.finsetSum_apply]
  by_cases hx : x = 1
  · subst x
    rw [coeff_one_one, pSum_yes pelem_one, sub_self]
    symm
    exact Finset.sum_eq_zero fun u _ => by simp [of_apply, u.property.2]
  rw [one_def, coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm hx), zero_sub]
  by_cases h : PElem p x
  · let u : Branch p G := ⟨x,h,hx⟩
    rw [pSum_yes h, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp [of_apply, u]
    intro v _ hv
    have hne : v.val ≠ x := fun he => hv (Subtype.ext he)
    simp [of_apply, hne]
  · rw [pSum_no h, neg_zero]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : v.val ≠ x := fun he => h (he ▸ v.property.1)
    simp [of_apply, hne]

theorem U_step [Fintype (Branch p G)] (x : G) :
    U p R G (basisVec R (ConjClasses.mk x)) =
      ∑ u : Branch p G, -(basisVec R (ConjClasses.mk (u.val * x))) := by
  rw [← classes_of, U, classOp_of (central_one.sub pSum_central), branch_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [neg_mul, map_neg, ← map_mul, classes_of]

omit [Finite G] in
theorem basisVec_cast (i j : ConjClasses G) :
    (basisVec ℤ i j : R) = basisVec R i j := by
  by_cases h : j = i
  · subst j; rw [basisVec_self, basisVec_self, Int.cast_one]
  rw [basisVec_ne h, basisVec_ne h, Int.cast_zero]

variable [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]

def transition (p : ℕ) (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] : Matrix (ConjClasses G) (ConjClasses G) ℤ :=
  LinearMap.toMatrixAlgEquiv' (U p ℤ G)

omit [Finite G] in
theorem mat_apply (f : Module.End R (ConjClasses G → R)) (i j : ConjClasses G) :
    LinearMap.toMatrixAlgEquiv' f i j = f (basisVec R j) i := by
  have h : Pi.single j (1 : R) = basisVec R j := by
    ext a
    by_cases ha : a = j
    · subst a; rw [Pi.single_eq_same, basisVec_self]
    rw [Pi.single_eq_of_ne ha, basisVec_ne ha]
  rw [LinearMap.toMatrixAlgEquiv'_apply, h]

theorem transition_red :
    red R (transition p G) = LinearMap.toMatrixAlgEquiv' (U p R G) := by
  let _ := Fintype.ofFinite (Branch p G)
  ext i j
  obtain ⟨y, rfl⟩ := j.exists_rep
  change ((LinearMap.toMatrixAlgEquiv' (U p ℤ G) i (ConjClasses.mk y) : ℤ) : R) = _
  rw [mat_apply, mat_apply, U_step, U_step, Finset.sum_apply, Finset.sum_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [Pi.neg_apply, Pi.neg_apply, Int.cast_neg, basisVec_cast]

theorem transition_trace (p s : ℕ) [Fact p.Prime] (k G : Type u)
    [Field k] [CharP k p] [IsAlgClosed k] [Group G] [Finite G]
    [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] :
    (p : ℤ)^(s+1) ∣ (transition p G ^ (p^(s+2))).trace -
      ((Nat.card (ConjClasses G) : ℤ) - z k G) := by
  let A := transition p G ^ (p^2)
  have he : red k A = LinearMap.toMatrixAlgEquiv' (U p k G ^ (p^2)) := by
    rw [show A = transition p G ^ (p^2) from rfl, map_pow, transition_red, map_pow]
  have hi : IsIdempotentElem (red k A) := by
    rw [he, IsIdempotentElem, ← map_mul, U_idempotent.eq]
  have hr : (red k A).rank + z k G = Nat.card (ConjClasses G) := by
    rw [he, Matrix.rank, ← Matrix.toLin'_apply']
    have hf : Matrix.toLin' (LinearMap.toMatrixAlgEquiv' (U p k G ^ (p^2))) =
        U p k G ^ (p^2) := Matrix.toLin'_toMatrix' _
    rw [hf, U_rank]
  rw [Nat.add_comm s 2, pow_add p 2 s, pow_mul, ← hr, Nat.cast_add, add_sub_cancel_right]
  exact trace_lift (p := p) hi s

end AWC
