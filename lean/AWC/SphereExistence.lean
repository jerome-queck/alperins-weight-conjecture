module

public import AWC.JointUnramified
public import AWC.SphereStable

/-! # A lower bound for covers of the sphere gives a saturated cover -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {D : Finset (Place C E)}

/-- The existence part needed over a punctured sphere, stated purely as a lower bound. -/
def LargeCovers (C F : Type) [Field C] [Field F] [Algebra C F] (W : Type*) [Group W] : Prop :=
  ∀ S₀ : Finset (Place C F), ∃ (S : Finset (Place C F))
    (M : Type) (_ : Field M) (_ : Algebra F M) (_ : Algebra C M)
    (_ : IsScalarTower C F M) (_ : FiniteDimensional F M) (_ : IsGalois F M),
    S₀ ⊆ S ∧ UnramifiedAway S M ∧ Nat.card W ^ (S.card - 1) ≤ Nat.card (Gal(M/F) →* W)

attribute [local instance 2000] Algebra.toSMul

omit [IsAlgClosed C] in
theorem Systems.saturate (h : Systems C F) (hl : LargeCovers C F G)
    (D : Finset (Place C E)) : Saturated F D G := by
  obtain ⟨_,v,_,hv⟩ := h E (project F D)
  obtain ⟨S,M,_,_,_,_,_,_,hs,hm,hg⟩ := hl (points F v)
  have he : UnramifiedAway S E := fun P hp => hv.away P (fun he => hp (hs he))
  let _ := Algebra.charZero_of_charZero C F
  obtain ⟨L,_,_,_,_,_,_,_,_,hj⟩ := joint_exists F E M
  let _ := ((algebraMap F L).comp (algebraMap C F)).toAlgebra
  let _ : IsScalarTower C F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₃₄ C F E L
  let _ := IsScalarTower.to₁₃₄ C F M L
  let _ := FiniteDimensional.right F E L
  let _ := FiniteDimensional.right F M L
  let _ := IsGalois.tower_top_of_isGalois F E L
  obtain ⟨_,_,_,ha⟩ := h L S
  obtain ⟨r,w,b,hb,hw⟩ := ha.trim (he.joint hm hj)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,r,w,b,?_,?_⟩
  · exact { hb with contains := fun _ hx => hb.contains (hs (hv.contains hx)) }
  rw [← hw,hb.size] at hg
  exact hb.toLoops.realizes (hg.trans (hom_increase L G))

theorem Systems.stable (h : Systems C F) (d : DoubleCover C F E)
    (hl : LargeCovers C F (Double G)) :
    StableCount p G D (generatingCount p D.card G) := by
  let _ := Fintype.ofFinite G
  exact Saturated.stable h d (h.saturate hl D)

end AWC.Arithmetic
