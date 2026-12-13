module

public import AWC.OrdinaryDegree
public import AWC.CommutatorKernel

/-! # Factorization of the characteristic polynomial over the integers -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
open Polynomial

theorem charpoly_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Module.End k (ι → k)) :
    (toMatrixAlgEquiv' f).charpoly = f.charpoly := by
  have h := f.charpoly_toMatrix (Pi.basisFun k ι)
  rw [LinearMap.toMatrix_eq_toMatrix'] at h
  exact h

theorem charpoly_red [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] :
    (integral G).charpoly.map (Int.castRingHom k) = (classOp (commSum k G)).charpoly := by
  rw [← Matrix.charpoly_map]
  change (red k (integral G)).charpoly = _
  rw [reduce_integral]
  exact charpoly_basis _

variable [IsAlgClosed k] [CharZero k]

theorem diagonalize [Fintype (SimpleClass k G)] [DecidableEq (SimpleClass k G)] :
    toMatrixAlgEquiv' (coord.conj (classOp (commSum k G))) =
      Matrix.diagonal (fun X : SimpleClass k G => (index X : k)^2) := by
  ext i j
  rw [toMatrixAlgEquiv'_apply,LinearEquiv.conj_apply]
  let w := (Pi.single j 1 : SimpleClass k G → k)
  have h := comm_traces_classes i (coord.symm w) 1
  rw [pow_one,pow_one,← coord_apply,← coord_apply,LinearEquiv.apply_symm_apply,
    factor_eq_cast] at h
  change coord (classOp (commSum k G) (coord.symm w)) i = _
  rw [h,Matrix.diagonal_apply]
  by_cases h' : i = j
  · subst j
    simp [w]
  simp [w,h']

theorem charpoly_zero [Fintype (SimpleClass k G)] :
    (classOp (commSum k G)).charpoly =
      ∏ i : SimpleClass k G, (X - C ((index i : k)^2)) := by
  classical
  rw [← LinearEquiv.charpoly_conj (coord (k:=k) (G:=G)),
    ← Matrix.charpoly_diagonal (fun i : SimpleClass k G => (index i : k)^2),← diagonalize]
  exact (charpoly_basis _).symm

theorem charpoly_int [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    [Fintype (SimpleClass k G)] :
    (integral G).charpoly =
      ∏ i : SimpleClass k G, (X - C ((index i : ℤ)^2)) := by
  apply Polynomial.map_injective (Int.castRingHom k) Int.cast_injective
  rw [charpoly_red,charpoly_zero]
  simp [Polynomial.map_prod]

end AWC.Ordinary
