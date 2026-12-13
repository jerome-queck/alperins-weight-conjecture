module

public import AWC.FixedResidue
public import TauCeti.FieldTheory.FunctionField.ConstantField

/-! # Exact constants in an intermediate function field embed in the final constants -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti
variable {S C D L : Type*} [Field S] [Field C] [Field D] [Field L]
  [Algebra S C] [Algebra C L] [Algebra S D] [Algebra D L] [Algebra S L]
  [IsScalarTower S C L] [IsScalarTower S D L] [FiniteDimensional S C] [FiniteDimensional S D]

theorem constant_tower (hD : IsFunctionField D L) (hd : IsIntegrallyClosedIn D L) :
    ∃ _ : Algebra C D, IsScalarTower S C D ∧ IsScalarTower C D L ∧ FiniteDimensional C D := by
  let f := IsScalarTower.toAlgHom S C L
  let g := IsScalarTower.toAlgHom S D L
  have h (c : C) : f c ∈ g.range :=
    ((hD.of_finiteDimensional (k := S)).isAlgebraic_iff_mem_range_algebraMap hD hd).mp
      ((Algebra.IsIntegral.isIntegral (R := S) c).map f).isAlgebraic
  let e := AlgEquiv.ofInjective g g.injective
  let a := e.symm.toAlgHom.comp (f.codRestrict g.range h)
  let _ := a.toAlgebra
  have ht : IsScalarTower S C D := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  refine ⟨inferInstance,ht,IsScalarTower.of_algebraMap_eq ?_,FiniteDimensional.right S C D⟩
  intro c
  exact congrArg Subtype.val (e.apply_symm_apply (⟨f c,h c⟩ : g.range)).symm

end AWC.Curve
