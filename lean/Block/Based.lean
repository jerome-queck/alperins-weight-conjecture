module

public import Block.Pullback

/-! # Semilinear symmetry transports the local choice -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]

def Based (m : ℕ) (z : K) (c : ℤ) (P : Place K B) (g : geometric K B U) : Prop :=
  ∃ W : Place K U, W.restrict K B = P ∧ g ∈ localGroup B W ∧ Response W g.val m z c

def Frame (m : ℕ) (z : K) (c : ℤ) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) : Prop :=
  ∀ P ∈ T, Based m z c P (u P)

variable [CharZero K] [IsGalois B U]

theorem local_card (W : Place K U) :
    Nat.card (localGroup B W) = Place.ramificationIdx B W :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_geometric _)).toEquiv).trans
    (inertia_card _)

theorem Based.move (hu : Based m z c P g) (h : Extends τ θ) (hs : Extends θ β) (hz : β z = z) :
    Based m z c (Place.equivOfRingEquiv β θ hs P) (geomConj h (h.trans hs) g) := by
  obtain ⟨W,rfl,hg,x,hx,ho,hv⟩ := hu
  let W' := Place.equivOfRingEquiv β τ (h.trans hs) W
  have e := local_conj h (h.trans hs) W
  have hc : Place.ramificationIdx B W' = Place.ramificationIdx B W := by
    rw [← local_card,← local_card,← e,Subgroup.card_map_of_injective
      (show Injective (geomConj h (h.trans hs)).toMonoidHom from (geomConj h (h.trans hs)).injective)]
  refine ⟨W',restrict_move h hs W,?_,τ x,(map_ne_zero _).mpr hx,?_,?_⟩
  · rw [← e]
    exact ⟨_,hg,rfl⟩
  · rw [hc,Place.ord_equivOfRingEquiv,τ.symm_apply_apply,ho]
  have ht : τ.symm (algebraMap K U z) = algebraMap K U z := by
    rw [(h.trans hs).symm _,β.symm_apply_eq.mpr hz.symm]
  rw [Place.valuation_equivOfRingEquiv,map_sub,map_div₀,ht,geomConj_val,overConj_apply,
    τ.symm_apply_apply,τ.symm_apply_apply]
  exact hv

end AWC.Block.Marked
