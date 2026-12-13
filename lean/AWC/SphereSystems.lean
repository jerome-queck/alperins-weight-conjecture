module

public import AWC.SphereRecords
public import AWC.SmallerTarget
public import AWC.ComplexComparison

/-! # Bounding counts above and below using covers of the sphere -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {D : Finset (Place C E)}

/-- The generators part of the theorem over a punctured sphere. -/
def Systems (C F : Type) [Field C] [Field F] [Algebra C F] : Prop :=
  ∀ (V : Type) [Field V] [Algebra F V] [Algebra C V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V] (S : Finset (Place C F)),
    ∃ (r : ℕ) (v : Fin r → Place C V) (a : Fin r → Gal(V/F)), SphereData S v a

/-- A sufficiently large cover of the sphere containing the double cover. -/
def Saturated (F : Type) [Field F] [Algebra C F] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E] (D : Finset (Place C E)) (W : Type*) [Group W] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra E L) (_ : Algebra C L)
    (_ : IsScalarTower F E L) (_ : IsScalarTower C E L) (_ : IsScalarTower C F L)
    (_ : FiniteDimensional F L) (_ : FiniteDimensional E L) (_ : IsGalois F L) (_ : IsGalois E L)
    (r : ℕ) (v : Fin r → Place C L) (a : Fin r → Gal(L/F)),
    SphereData (project F D) v a ∧ Realizes a W

attribute [local instance 2000] Algebra.toSMul

theorem Systems.upper (h : Systems C F) (d : DoubleCover C F E)
    (V : Type) [Field V] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] [IsGalois E V] :
    Nat.card (Maps p D V G) ≤ allCount p D.card G := by
  let _ := ((algebraMap E V).comp (algebraMap F E)).toAlgebra
  let _ : IsScalarTower F E V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ C F E V
  let _ := Algebra.charZero_of_charZero C F
  let _ := FiniteDimensional.trans F E V
  let Ω := AlgebraicClosure V
  let _ := ((algebraMap V Ω).comp (algebraMap F V)).toAlgebra
  let _ : IsScalarTower F V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans F V Ω⟩
  let M := normalClosure F V Ω
  let _ := ((algebraMap V M).comp (algebraMap E V)).toAlgebra
  let _ : IsScalarTower E V M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ F E V M
  let _ := ((algebraMap V M).comp (algebraMap C V)).toAlgebra
  let _ : IsScalarTower C V M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ C E V M
  let _ := IsScalarTower.to₁₂₄ C F V M
  let _ : IsGalois F M := ⟨⟩
  let _ := IsGalois.tower_top_of_isGalois F E M
  let _ := IsGalois.tower_top_of_isGalois F V M
  let _ := FiniteDimensional.right F E M
  let _ := FiniteDimensional.right F V M
  obtain ⟨_,_,_,hm⟩ := h M (project F D)
  exact (maps_mono (V:=M) p D).trans (hm.upper d)

end AWC.Arithmetic
