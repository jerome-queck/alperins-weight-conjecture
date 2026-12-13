module

public import AWC.DeckLimit
public import AWC.DeckAlgebraic

/-! # Deck transformations extend holomorphically to a finite filling -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TauCeti RiemannSurface Filter Topology AWC.Sphere
open scoped Manifold
variable {X E H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [TopologicalSpace E] [Group H]
local notation "B" => OnePoint ℂ
variable {p : E → B} {i : E → X} {b : FiniteHolomorphicMap X B}

theorem extend_deck (hi : IsOpenEmbedding i) (hc : (range i)ᶜ.Finite)
    (hp : IsLocalHomeomorph p) (he : ∀ x, b (i x) = p x)
    {d : E → E} (hd : Continuous d) (hdp : ∀ x, p (d x) = p x) :
    ∃ g : X → X, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ (∀ x, g (i x) = i (d x)) ∧ ∀ x, b (g x) = b x := by
  let f := Function.extend i (i ∘ d) id
  have hf : f ∘ i = i ∘ d := Function.extend_comp hi.injective _ _
  have hk : ∀ x ∈ range i, ContinuousAt f x := by
    rintro _ ⟨x,rfl⟩
    rw [← hi.continuousAt_iff,hf]
    exact (hi.continuous.comp hd).continuousAt
  have ht : ∀ x ∈ range i, b (f x) = b x := by
    rintro _ ⟨x,rfl⟩
    rw [show f (i x) = i (d x) from congrFun hf x,he,he,hdp]
  obtain ⟨g,hg,hg',hg''⟩ := extend_lift b hc hk ht
  have hgi (x : E) : g (i x) = i (d x) := (hg' (mem_range_self x)).trans (congrFun hf x)
  refine ⟨g,?_,hgi,congrFun hg''⟩
  refine hc.mdifferentiable_of_continuous_of_compl hg ?_
  rw [compl_compl]
  rintro _ ⟨x,rfl⟩
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply mdifferentiableAt_of_comp_of_injOn hg.continuousAt (g:=b)
    (Eventually.of_forall b.holomorphic) _ (by rw [hg'']; exact Eventually.of_forall b.holomorphic)
  obtain ⟨e,hx,he'⟩ := hp (d x)
  rw [hgi]
  refine ⟨i '' e.source,(hi.isOpenMap _ e.open_source).mem_nhds (mem_image_of_mem i hx),?_⟩
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
  rw [he,he,he'] at h
  exact congrArg i (e.injOn hy hz h)

structure Deck (p : E → B) (H : Type) [Group H] where
  d : H → E → E
  smooth : ∀ h, Continuous (d h)
  one : ∀ x, d 1 x = x
  mul : ∀ g h x, d (g*h) x = d h (d g x)
  over : ∀ h x, p (d h x) = p x
  free : ∀ x, Injective (fun g => d g x)

theorem Deck.promote (a : Deck p H) (hi : IsOpenEmbedding i) (hc : (range i)ᶜ.Finite)
    (hd : DenseRange i) (hp : IsLocalHomeomorph p) (he : ∀ x, b (i x) = p x) :
    ∃ A : Action b H, ∀ x, Injective fun g => A.d g (i x) := by
  choose g hg hgi ho using fun k => extend_deck hi hc hp he (a.smooth k) (a.over k)
  have h1 : g 1 = id := hd.equalizer (hg 1).continuous continuous_id (by ext; simp [hgi,a.one])
  have hm (k l : H) : g (k*l) = g l ∘ g k :=
    hd.equalizer (hg _).continuous ((hg l).continuous.comp (hg k).continuous)
      (by ext; simp [hgi,a.mul])
  refine ⟨⟨g,congrFun h1,fun k l => congrFun (hm k l),hg,ho⟩,?_⟩
  intro x j k h
  change g j (i x) = g k (i x) at h
  rw [hgi,hgi] at h
  exact a.free x (hi.injective h)

end AWC.Surface
