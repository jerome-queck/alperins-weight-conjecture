-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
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

section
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

end

/-! ## A lower bound for the degree over algebraically closed constants -/

section
theorem degree_bound [Algebra B E] [Algebra B V] [Algebra E V] [IsScalarTower B E V]
    [Algebra C E] [Algebra C V] [IsScalarTower C E V]
    [Algebra B U] [Algebra U V] [IsScalarTower B U V] [FiniteDimensional E V]
    (h : constantCompositum B C E = ⊤) :
    finrank (constantCompositum U C V) V ≤ finrank E V := by
  let f := IsScalarTower.toAlgHom B E V
  have hh := f.finrank_fieldRange (fun _ => rfl)
  let _ : FiniteDimensional f.fieldRange V := FiniteDimensional.of_finrank_pos
    (hh.symm ▸ finrank_pos (R:=E) (M:=V))
  have hl : f.fieldRange ≤ (constantCompositum U C V).restrictScalars B := by
    rw [compositum_image h]
    exact (constantCompositum_le_iff _ _ _).mpr fun _ => algebraMap_mem_constantCompositum _ _ _ _
  rw [← hh]
  exact finrank_le_of_le_left hl

variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]

attribute [local instance 2000] Algebra.toSMul

theorem geometric_degree [CharZero K] [Algebra.IsAlgebraic K C] [FiniteDimensional B U]
    [FiniteDimensional E V] (he : constantCompositum B C E = ⊤)
    (hv : constantCompositum U C V = ⊤) :
    Nat.card (geometric K B U) ≤ finrank E V := by
  let R := algebraicClosure K U
  let D := fixedField (geometric K B U)
  let _ := ((algebraMap U V).comp (algebraMap R U)).toAlgebra
  let _ : IsScalarTower R U V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ K R U V
  obtain ⟨_,_,_⟩ := embed_constants (K:=K) (U:=R) (C:=C) (V:=V)
  have hr (c : R) : algebraMap R U c ∈ D := (mem_fixedField_iff _ _).mpr fun f hf =>
    geom_iff.mp hf _ (mem_algebraicClosure_iff.mp c.property)
  let _ := ((algebraMap R U).codRestrict D hr).toAlgebra
  let _ : IsScalarTower R D U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap U V).comp (algebraMap D U)).toAlgebra
  let _ : IsScalarTower D U V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ B D U V
  let _ := Algebra.charZero_of_charZero K R
  let _ := Algebra.IsAlgebraic.tower_top (K:=K) (A:=C) R
  have hd := finrank_over_constantCompositum_eq_finrank_of_constantCompositum_eq_top
    (k:=R) (E:=D) (inferInstance : IsIntegrallyClosedIn R U) hv
  rw [← finrank_fixedField_eq_card,← hd]
  exact degree_bound he

end

/-! ## The geometric group is the Galois group after extending constants -/

variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]

def pull (K C B U : Type) [Field K] [Field C] [Field B] [Field U]
    [Algebra B U] [Algebra B E] [Algebra B V] [Algebra U V] [IsScalarTower B E V]
    [IsScalarTower B U V] [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E]
    [Algebra C V] [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V]
    [IsAlgClosed C] [IsGalois B U] :
    Gal(V/E) →* geometric K B U :=
  ((AlgEquiv.restrictNormalHom U).comp (AlgEquiv.restrictScalarsHom B)).codRestrict _ <| by
    intro f x hx
    apply (algebraMap U V).injective
    change algebraMap U V (((f.restrictScalars B).restrictNormal U) x) = _
    rw [AlgEquiv.restrictNormal_commutes]
    obtain ⟨c,hc⟩ := algebraic_const (K:=K) (C:=C)
      ((hx.isIntegral.map (IsScalarTower.toAlgHom K U V)).isAlgebraic)
    change algebraMap C V c = algebraMap U V x at hc
    rw [← hc,IsScalarTower.algebraMap_apply C E V]
    exact f.commutes _

omit [FiniteDimensional B U] [FiniteDimensional E V] [IsGalois E V] in
theorem pull_apply (f : Gal(V/E)) (x : U) :
    algebraMap U V ((pull K C B U f).val x) = f (algebraMap U V x) :=
  (f.restrictScalars B).restrictNormal_commutes U x

omit [FiniteDimensional B U] [FiniteDimensional E V] [IsGalois E V] in
theorem pull_inj (h : constantCompositum U C V = ⊤) :
    Injective (pull K C B U (V:=V) (E:=E)) := by
  intro f g he
  have hh : f.toRingEquiv.toRingHom = g.toRingEquiv.toRingHom := by
    apply compositum_ext h
    · intro x
      change f (algebraMap U V x) = g (algebraMap U V x)
      rw [← pull_apply (K:=K) (C:=C) (B:=B),he,pull_apply]
    · intro c
      rw [IsScalarTower.algebraMap_apply C E V]
      exact (f.commutes _).trans (g.commutes _).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x

variable [CharZero K] [Algebra.IsAlgebraic K C]

def geometricEquiv (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤) :
    Gal(V/E) ≃* geometric K B U :=
  MulEquiv.ofBijective (pull K C B U) <| by
    have hi := pull_inj (K:=K) (B:=B) (E:=E) hv
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
    rw [IsGalois.card_aut_eq_finrank]
    exact geometric_degree he hv

end AWC.Arithmetic
