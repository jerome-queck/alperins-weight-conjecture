module

public import AWC.PunctureBasis
public import AWC.SurfaceSeparation
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Manifold.Complex.Chart

/-! # Extending lifts across finitely many missing points using connected cluster sets -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TauCeti RiemannSurface Filter Topology AWC.Sphere
open scoped Manifold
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
  exact ⟨y,(tendsto_comp_chartAt_symm_nhdsNE_iff (H:=ℂ) (x:=x)).mp
    (tendsto_nhds_of_unique_mapClusterPt fun _ h => hu h hy),hpt hy⟩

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

end AWC.Surface
