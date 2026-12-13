module

public import AWC.CaptureCover
public import AWC.CoverComparison

/-! # A stable geometric count suffices over a nonclosed constant field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable {G : Type*} [Group G] {p m : ℕ} [Algebra C E]

/-- Every sufficiently large finite Galois extension gives the same count. -/
def StableCount (p : ℕ) (G : Type*) [Group G] (D : Finset (Place C E)) (m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L),
    ∀ (V : Type) [Field V] [Algebra E V] [Algebra C V] [IsScalarTower C E V]
      [FiniteDimensional E V] [IsGalois E V] [Algebra L V] [IsScalarTower E L V],
      Nat.card (Covers p D V G) = m

variable [Algebra K B] [Algebra K C] [Algebra K E] [Algebra B E]
    [IsScalarTower K B E] [IsScalarTower K C E]
    [IsAlgClosed C] [CharZero K] [Algebra.IsAlgebraic K C] [Algebra.IsIntegral B E]
    {T : Finset (Place K B)} {D : Finset (Place C E)} {θ : B ≃+* B}

theorem StableCount.realize (hm : StableCount p G D m)
    (h : IsFunctionField C E) (he : constantCompositum B C E = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) (ht : IsOfFinOrder θ) :
    CountRealized p G T θ m := by
  obtain ⟨L,_,_,_,hl⟩ := hm
  let _ := Algebra.charZero_of_charZero K B
  obtain ⟨U,V,_,_,_,_,_,_,_,_,_,_,_,_,_,_,τ,hτ,hv⟩ := capture_cover (E:=E) L ht
  let _ := ((algebraMap B U).comp (algebraMap K B)).toAlgebra
  let _ : IsScalarTower K B U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap E V).comp (algebraMap C E)).toAlgebra
  let _ : IsScalarTower C E V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap B V).comp (algebraMap K B)).toAlgebra
  let _ : IsScalarTower K B V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₃₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K B E V
  let _ := IsScalarTower.to₁₂₄ K C E V
  exact ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,τ,hτ,(Nat.card_congr (coverEquiv h he (exchange he hv) hd)).trans (hl V)⟩

end AWC.Arithmetic
