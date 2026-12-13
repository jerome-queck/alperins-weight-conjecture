module

public import AWC.SphereSystems

/-! # Stability and surjectivity from a single sufficiently large Galois cover -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {D : Finset (Place C E)}

theorem Saturated.stable (h : Systems C F) (d : DoubleCover C F E)
    (hs : Saturated F D (Double G)) :
    StableCount p G D (generatingCount p D.card G) := by
  obtain ⟨L,_,_,_,_,_,_,_,_,_,_,_,r,v,a,ha,hf⟩ := hs
  refine ⟨L,inferInstance,inferInstance,inferInstance,?_⟩
  intro V _ _ _ _ _ _ _ _
  let _ := IsScalarTower.to₁₃₄ C E L V
  let _ := FiniteDimensional.right E L V
  let _ := IsGalois.tower_top_of_isGalois E L V
  have hh (H : Subgroup G) : Nat.card (Maps p D V H) = allCount p D.card H := by
    apply le_antisymm (h.upper d V)
    rw [← ha.count (p:=p) d (hf.subgroup ha.toLoops H)]
    exact maps_mono p D
  apply Nat.cast_injective (R:=ℤ)
  rw [← sieve_covers,← sieve_tuples]
  exact congrArg sieve (funext fun H => congrArg Nat.cast (hh H))

end AWC.Arithmetic
