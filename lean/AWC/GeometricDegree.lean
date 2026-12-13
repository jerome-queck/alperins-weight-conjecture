module

public import AWC.CompositumFacts

/-! # A lower bound for the degree over algebraically closed constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]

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

end AWC.Arithmetic
