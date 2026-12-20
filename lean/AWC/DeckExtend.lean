-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PunctureBasis
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import AWC.DeckField
public import TauCeti.Topology.Covering.Proper

/-! # Extending lifts across finitely many missing points using connected cluster sets -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TauCeti RiemannSurface Filter Topology AWC.Sphere
open scoped Manifold

section
variable {X E H : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] [CompactSpace X] [TopologicalSpace E] [Group H]
local notation "B" => OnePoint ℂ

variable (b : FiniteHolomorphicMap X B) {f : X → X}

theorem deck_limit (x : X) (hc : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z)
    (hb : ∀ᶠ z in 𝓝[≠] x, b (f z) = b z) :
    ∃ y : X, Tendsto f (𝓝[≠] x) (𝓝 y) ∧ b y = b x := by
  let e := chartAt ℂ x
  let l := 𝓝[≠] e x
  let g := f ∘ e.symm
  have he : Tendsto e.symm l (𝓝[≠] x) := tendsto_chartAt_symm_nhdsNE x
  have hgc : ∀ᶠ z in l, ContinuousAt g z := by
    filter_upwards [he.eventually hc,nhdsWithin_le_nhds
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))] with z hz h
    exact hz.comp (e.continuousAt_symm h)
  have ht : Tendsto (b ∘ g) l (𝓝 (b x)) :=
    ((b.holomorphic x).continuousAt.tendsto.comp
      (he.mono_right nhdsWithin_le_nhds)).congr' ((he.eventually hb).mono fun _ h => h.symm)
  have hpt {y : X} (hy : MapClusterPt y l g) : b y = b x := by
    have h' : ClusterPt (b y) (𝓝 (b x)) :=
      (hy.continuousAt_comp (b.holomorphic y).continuousAt).clusterPt.mono ht
    exact not_not.mp fun hn => h'.ne ((disjoint_nhds_nhds.mpr hn).eq_bot)
  have hfin : {y | MapClusterPt y l g}.Finite := (b.finite_fiber (b x)).subset fun _ h => hpt h
  have hr : ConnectedBasis l := around_connected (some (e x))
  have hu := (hr.cluster hgc).isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_mapClusterPt (u:=g) (f:=l) (by simp)
  have hg : Tendsto g l (𝓝 y) := tendsto_nhds_of_unique_mapClusterPt fun _ h => hu h hy
  refine ⟨y, (hg.comp (tendsto_chartAt_nhdsNE x)).congr' ?_, hpt hy⟩
  filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds (mem_chart_source ℂ x))] with z hz
  exact congrArg f (e.left_inv hz)

theorem extend_lift {U : Set X} (hu : Uᶜ.Finite)
    (hc : ∀ x ∈ U, ContinuousAt f x) (hb : ∀ x ∈ U, b (f x) = b x) :
    ∃ g : X → X, Continuous g ∧ EqOn g f U ∧ b ∘ g = b := by
  have h (x : X) : ∀ᶠ z in 𝓝[≠] x, z ∈ U := (nhdsNE_le_cofinite x)
    (show U ∈ cofinite by rwa [mem_cofinite])
  choose g hg he using fun x => deck_limit b x ((h x).mono hc) ((h x).mono hb)
  have hgf : EqOn g f U := by
    intro x hx
    let _ := (tendsto_chartAt_symm_nhdsNE (H:=ℂ) x).neBot
    exact tendsto_nhds_unique (hg x) ((hc x hx).tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨g,continuous_iff_continuousAt.mpr ?_,hgf,funext he⟩
  intro x
  exact continuousAt_iff_punctured_nhds.mpr ((hg x).congr' ((h x).mono fun _ h' => (hgf h').symm))

end

/-! ## Deck transformations extend holomorphically to a finite filling -/

variable {X E H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [TopologicalSpace E] [Group H]

section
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

end

/-! ## A finite cover of the punctured sphere and its completion -/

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
