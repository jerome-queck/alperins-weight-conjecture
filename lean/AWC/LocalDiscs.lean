module

public import AWC.DiscWindow
public import AWC.DiscComponents

/-! # Parametrizing all the ends over one omitted point -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

structure Ends (p : E → B) (Ω : Set B) (z : B) extends Window Ω z where
  J : Type
  [fin : Finite J]
  e : J → ℕ
  pos : ∀ j, e j ≠ 0
  φ : J → 𝔻* → E
  openEmb : ∀ j, IsOpenEmbedding (φ j)
  power : ∀ j w, p (φ j w) = f (w.val ^ e j)
  separate : Pairwise fun j k => Disjoint (range (φ j)) (range (φ k))
  cover : ∀ x, p x ∈ range toWindow.punctured → ∃ j, x ∈ range (φ j)

attribute [instance] Ends.fin

theorem ends_exist (hp : Projection p Ω) (z : B) : Nonempty (Ends p Ω z) := by
  obtain ⟨d⟩ := window_exists hp.missing z
  let R := range d.punctured
  let h := d.embedding.isEmbedding.toHomeomorph
  let f : (p ⁻¹' R) → 𝔻* := h.symm ∘ R.restrictPreimage p
  have hf : IsCoveringMap f :=
    (hp.covering.mono d.subset).isCoveringMap_restrictPreimage.homeomorph_comp h.symm
  have hu (x : p ⁻¹' R) : p x = d.punctured (f x) :=
    congrArg Subtype.val (h.apply_symm_apply (R.restrictPreimage p x)).symm
  have hfin (w) : (f ⁻¹' {w}).Finite :=
    ((hp.finite (d.punctured w)).preimage Subtype.val_injective.injOn).subset
      fun x hx => (hu x).trans (congrArg d.punctured hx)
  choose e he φ hφ hpow hr using component_power hf hfin
  refine ⟨{ toWindow := d
            J := ConnectedComponents (p ⁻¹' R)
            fin := components_finite hf hfin
            e := e
            pos := he
            φ := fun j => Subtype.val ∘ φ j
            openEmb := fun j =>
              (d.embedding.isOpen_range.preimage hp.cont).isOpenEmbedding_subtypeVal.comp (hφ j)
            power := fun j w => (hu _).trans ((congrArg d.punctured (hpow j w)).trans
              (congrArg d.f (coe_puncturedDiscPow_apply _ _)))
            separate := ?_
            cover := ?_ }⟩
  · intro j k hjk
    apply disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,heq⟩
    have h' : φ k v = φ j u := Subtype.ext heq
    exact hjk (((hr j _).mp (mem_range_self _)).symm.trans ((hr k _).mp ⟨v,h'⟩))
  · intro x hx
    let y : p ⁻¹' R := ⟨x,hx⟩
    obtain ⟨u,hu'⟩ := (hr (ConnectedComponents.mk y) y).mpr rfl
    exact ⟨_,u,congrArg Subtype.val hu'⟩

end AWC.Surface
