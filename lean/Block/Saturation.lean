module

public import Block.Record

/-! # Stability of the count under every further Galois extension -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]
variable {G : Type*} [Group G] [Finite G] {p : ℕ} {D : Finset (Place C E)}

attribute [local instance 2000] Algebra.toSMul

theorem all_upper (h : Systems C F) (d : DoubleCover C F E)
    (V : Type) [Field V] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] [IsGalois E V] :
    Nat.card (MarkedMaps p D V G) ≤ count p D.card G := by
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
  obtain ⟨_,_,_,hm⟩ := h M (Arithmetic.project F D)
  exact (increase (V:=M) p D).trans (upper hm d)

variable {L : Type} [Field L] [Algebra C L] [Algebra E L] [Algebra F L]
    [IsScalarTower C E L] [IsScalarTower C F L] [IsScalarTower F E L] [FiniteDimensional F L]
    [FiniteDimensional E L] [IsGalois F L] [IsGalois E L]
    {r : ℕ} {v : Fin r → Place C L} {a : Fin r → Gal(L/F)}

theorem saturation (h : Systems C F) (d : DoubleCover C F E)
    (ha : SphereData (Arithmetic.project F D) v a) (hf : Realizes a (Double G))
    (V : Type) [Field V] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] [IsGalois E V] [Algebra L V] [IsScalarTower E L V] :
    let _ := IsScalarTower.to₁₃₄ C E L V
    let _ := FiniteDimensional.right E L V
    let _ := IsGalois.tower_top_of_isGalois E L V
    Bijective (inflate (p:=p) (G:=G) (T:=D) (E:=L) (V:=V)) := by
  let _ := IsScalarTower.to₁₃₄ C E L V
  let _ := FiniteDimensional.right E L V
  let _ := IsGalois.tower_top_of_isGalois E L V
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inflate_inj p D,?_⟩
  apply le_antisymm (increase p D)
  rw [full ha d hf]
  exact all_upper h d V

end AWC.Block.Marked
