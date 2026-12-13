module

public import TauCeti.Topology.Covering.PuncturedDisc
public import TauCeti.Topology.IsLocalHomeomorph

/-! # Each connected component over a punctured disc has a power parametrization -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {f : E → 𝔻*}

theorem component_power (hf : IsCoveringMap f) (hfin : ∀ w, (f ⁻¹' {w}).Finite)
    (j : ConnectedComponents E) :
    ∃ (e : ℕ) (he : e ≠ 0) (φ : 𝔻* → E), IsOpenEmbedding φ ∧
      (∀ w, f (φ w) = puncturedDiscPow he w) ∧
      ∀ x, x ∈ range φ ↔ ConnectedComponents.mk x = j := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe j
  let A := {y ∈ connectedComponent x | f y = f x}
  have hfA : A.Finite := (hfin (f x)).subset fun _ hy => hy.2
  have he := ((Set.ncard_pos hfA).mpr ⟨x,mem_connectedComponent,rfl⟩).ne'
  obtain ⟨h,hh⟩ := (hf.exists_homeomorph_connectedComponent_puncturedDiscPow_comp_eq_iff
    hfin x he (f x)).mpr rfl
  have : LocallyPathConnectedSpace 𝔻* := (isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  have := hf.isLocalHomeomorph.locallyPathConnectedSpace
  refine ⟨_,he,Subtype.val ∘ h.symm,
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding,?_,?_⟩
  · intro w
    have ht := congrFun hh (h.symm w)
    rw [comp_apply,h.apply_symm_apply] at ht
    exact ht.symm
  · intro y
    rw [range_comp,h.symm.surjective.range_eq,image_univ,Subtype.range_val,
      ← connectedComponents_preimage_singleton]
    rfl

theorem components_finite (hf : IsCoveringMap f) (hfin : ∀ w, (f ⁻¹' {w}).Finite) :
    Finite (ConnectedComponents E) := by
  let w := puncturedDiscBasepoint
  let _ := (hfin w).to_subtype
  apply Finite.of_surjective (fun x : f ⁻¹' {w} => ConnectedComponents.mk x.val)
  intro j
  obtain ⟨e,he,φ,_,hp,hr⟩ := component_power hf hfin j
  obtain ⟨⟨u,hu⟩⟩ := (Nat.card_ne_zero.mp ((card_puncturedDiscPow_preimage_singleton he w).trans_ne he)).1
  exact ⟨⟨φ u,(hp u).trans hu⟩,(hr _).mp (mem_range_self _)⟩

end AWC.Surface
