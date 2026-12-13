module

public import AWC.DeckExtend
public import TauCeti.Topology.Covering.Proper

/-! # A finite cover of the punctured sphere and its completion -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TauCeti RiemannSurface Filter Topology AWC.Sphere
open scoped Manifold
variable {X E H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [TopologicalSpace E] [Group H]
local notation "B" => OnePoint ℂ

structure Projection (p : E → B) (Ω : Set B) : Prop where
  missing : Ωᶜ.Finite
  land : ∀ x, p x ∈ Ω
  covering : IsCoveringMapOn p Ω
  finite : ∀ y, (p ⁻¹' {y}).Finite

variable {Ω : Set B} {p : E → B}

theorem Projection.localHomeo (h : Projection p Ω) : IsLocalHomeomorph p :=
  fun x => h.covering.isLocalHomeomorphOn x (h.land x)

theorem Projection.cont (h : Projection p Ω) : Continuous p := h.localHomeo.continuous

def Filled (p : E → B) (Ω : Set B) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ) 1 Y)
    (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
    (b : FiniteHolomorphicMap Y B) (i : E → Y), IsOpenEmbedding i ∧ DenseRange i ∧
      (range i)ᶜ.Finite ∧ (∀ x, b (i x) = p x) ∧ ∀ y, b y ∈ Ω → y ∈ range i

def Filling : Prop :=
  ∀ {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    {p : E → B} {Ω : Set B}, Projection p Ω → Filled p Ω

def RegularCover (Ω : Set B) (H : Type) [Group H] : Prop :=
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ConnectedSpace E)
    (p : E → B), Projection p Ω ∧ Nonempty (Deck p H) ∧
      ∀ y ∈ Ω, Nat.card (p ⁻¹' {y}) = Nat.card H

theorem RegularCover.realizes (h : RegularCover Ω H) (hf : Filling)
    (S : Finset (Place ℂ Base)) (hs : ∀ z : ℂ, point (some z) ∉ S → (z : B) ∈ Ω) :
    Realized S H := by
  obtain ⟨E,_,_,_,p,hp,⟨d⟩,hc⟩ := h
  obtain ⟨Y,_,_,_,_,_,_,b,i,hi,hd,hu,he,hpre⟩ := hf hp
  obtain ⟨a,ha⟩ := d.promote hi hu hd hp.localHomeo he
  refine ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,b,a,fun z hz => ⟨?_,?_⟩⟩
  · have h' : b ⁻¹' {(z : B)} = i '' (p ⁻¹' {(z : B)}) := by
      ext y
      constructor
      · intro hy
        have hy' : b y = z := hy
        obtain ⟨x,rfl⟩ := hpre y (hy'.symm ▸ hs z hz)
        exact ⟨x,(he x).symm.trans hy',rfl⟩
      rintro ⟨x,hx,rfl⟩
      exact (he x).trans hx
    rw [h',Nat.card_coe_set_eq,hi.injective.injOn.ncard_image,← Nat.card_coe_set_eq]
    exact hc _ (hs z hz)
  · intro y hy
    obtain ⟨x,rfl⟩ := hpre y (hy.symm ▸ hs z hz)
    exact ha x

end AWC.Surface
