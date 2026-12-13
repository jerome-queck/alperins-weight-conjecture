module

public import AWC.OrdinaryTheorem
public import Mathlib.RingTheory.Ideal.GoingUp

/-! # Reductions of the algebraic integers -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
/-- All ordinary central character values lie in this subring. -/
abbrev Integers (F : Type*) [Field F] := integralClosure ℤ F

variable {F k : Type u} [Field F] [Field k]

theorem reduction_exists (F k : Type u) [Field F] [CharZero F] [Field k] [IsAlgClosed k] :
    Nonempty (Integers F →+* k) := by
  let O := Integers F
  let f := Int.castRingHom k
  have _ := RingHom.ker_isPrime f
  obtain ⟨J,_,hJ,hp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f)
    (⊥ : Ideal O) (by rw [Ideal.under_bot]; exact bot_le)
  let I := Ideal.comap (algebraMap ℤ O) J
  have eq : I = RingHom.ker f := hp
  let r := Ideal.Quotient.lift I f (fun a h => (show a ∈ RingHom.ker f from eq ▸ h))
  let _ := r.toAlgebra
  have hi : Injective (algebraMap (ℤ ⧸ I) k) := by
    apply (injective_iff_map_eq_zero r).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (eq.symm ▸ (show a ∈ RingHom.ker f from hx))
  have _ : Module.IsTorsionFree (ℤ ⧸ I) k := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have _ : Module.IsTorsionFree (ℤ ⧸ I) (O ⧸ J) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  have _ : Algebra.IsIntegral (ℤ ⧸ I) (O ⧸ J) := Algebra.IsIntegral.quotient (R := ℤ) (I := J)
  have _ : Algebra.IsAlgebraic (ℤ ⧸ I) (O ⧸ J) := Algebra.IsIntegral.isAlgebraic
  let g : (O ⧸ J) →ₐ[ℤ ⧸ I] k := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk J)⟩

end AWC.Block.Character
