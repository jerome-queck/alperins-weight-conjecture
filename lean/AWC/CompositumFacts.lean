module

public import AWC.GeometricGroup
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified

/-! # Extension to an algebraically closed constant field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]

theorem compositum_image [Algebra B E] [Algebra B V] [Algebra E V] [IsScalarTower B E V]
    [Algebra C E] [Algebra C V] [IsScalarTower C E V]
    (h : constantCompositum B C E = ⊤) :
    (IsScalarTower.toAlgHom B E V).fieldRange = constantCompositum B C V := by
  rw [AlgHom.fieldRange_eq_map,← h,constantCompositum_def,adjoin_map,← Set.range_comp,
    constantCompositum_def,IsScalarTower.algebraMap_eq C E V]
  rfl

theorem compositum_ext [Algebra U V] [Algebra C V] (h : constantCompositum U C V = ⊤)
    {L : Type} [Field L] {f g : V →+* L}
    (hu : ∀ x : U, f (algebraMap U V x) = g (algebraMap U V x))
    (hc : ∀ c : C, f (algebraMap C V c) = g (algebraMap C V c)) : f = g := by
  refine RingHom.ext fun x => ?_
  rw [constantCompositum_def] at h
  have hx : x ∈ adjoin U (Set.range (algebraMap C V)) := h.symm ▸ mem_top
  induction hx using adjoin_induction with
  | mem x hx => obtain ⟨c,rfl⟩ := hx;exact hc _
  | algebraMap x => exact hu _
  | add _ _ _ _ h1 h2 => rw [map_add,map_add,h1,h2]
  | inv _ _ h1 => rw [map_inv₀,map_inv₀,h1]
  | mul _ _ _ _ h1 h2 => rw [map_mul,map_mul,h1,h2]

variable [Algebra K C] [Algebra K V] [Algebra C V] [IsScalarTower K C V] [IsAlgClosed C]

theorem algebraic_const {x : V} (hx : IsAlgebraic K x) : ∃ c, algebraMap C V c = x :=
  (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp isIntegrallyClosedIn_of_isAlgClosed) x
    (hx.extendScalars (algebraMap K C).injective)

theorem embed_constants [Algebra K U] [Algebra U V] [IsScalarTower K U V]
    [Algebra.IsAlgebraic K U] :
    ∃ _ : Algebra U C, IsScalarTower K U C ∧ IsScalarTower U C V := by
  let f := IsScalarTower.toAlgHom K U V
  let g := IsScalarTower.toAlgHom K C V
  have h (x : U) : f x ∈ g.range :=
    algebraic_const (C:=C) ((Algebra.IsIntegral.isIntegral (R:=K) x).map f).isAlgebraic
  let e := AlgEquiv.ofInjective g g.injective
  let a := e.symm.toAlgHom.comp (f.codRestrict g.range h)
  let _ := a.toAlgebra
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm),
    IsScalarTower.of_algebraMap_eq ?_⟩
  intro c
  exact congrArg Subtype.val (e.apply_symm_apply (⟨f c,h c⟩ : g.range)).symm

end AWC.Arithmetic
