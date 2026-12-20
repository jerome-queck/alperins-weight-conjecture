-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.Topology.PunctureFilling
public import AWC.LocalDiscs
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
public import TauCeti.Geometry.Manifold.Complex.Chart

/-! # Completing a finite cover at its punctures -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff

/-! ## Separating the ends of a finite cover of a punctured sphere -/

section
section
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

structure Family (p : E → B) (Ω : Set B) where
  proj : Projection p Ω
  over : ∀ z : (Ωᶜ : Set B), Ends p Ω z

namespace Family
open PunctureFilling
variable (a : Family p Ω)

abbrev Index := Σ z : (Ωᶜ : Set B), (a.over z).J

instance finiteIndex : Finite a.Index := by
  let _ := a.proj.missing.to_subtype
  unfold Index
  infer_instance

def chart (i : a.Index) := (a.over i.1).φ i.2
def degree (i : a.Index) := (a.over i.1).e i.2
def value (i : a.Index) := i.1.val

theorem emb (i : a.Index) : IsOpenEmbedding (a.chart i) := (a.over i.1).openEmb i.2
theorem cont (i : a.Index) : Continuous (a.chart i) := (a.emb i).continuous

theorem tendsto_end (i : a.Index) :
    Tendsto p (map (a.chart i) (comap (Subtype.val : 𝔻* → ℂ) (𝓝 0))) (𝓝 (a.value i)) := by
  let d := a.over i.1
  have ht := (tendsto_comap (f:=(Subtype.val : 𝔻* → ℂ)) (x:=𝓝 0)).pow (d.e i.2)
  rw [zero_pow (d.pos _)] at ht
  have h := (d.emb.continuous.tendsto 0).comp ht
  rw [d.zero] at h
  apply tendsto_map'_iff.mpr
  exact h.congr (fun w => (d.power i.2 w).symm)

theorem t2 [T2Space E] : T2Space (PunctureFilling a.chart) := by
  apply PunctureFilling.t2Space a.cont (fun i => (a.emb i).isOpenMap)
  · intro i x
    have he : p x ≠ a.value i := fun h => i.1.property ((show p x = i.1.val from h) ▸ a.proj.land x)
    exact (a.proj.cont.tendsto x).disjoint (disjoint_nhds_nhds.mpr he) (a.tendsto_end i)
  rintro ⟨z,j⟩ ⟨w,k⟩ h
  by_cases e : z = w
  · subst w
    have hj : j ≠ k := fun hk => h (by rw [hk])
    exact disjoint_of_disjoint_of_mem ((a.over z).separate hj) range_mem_map range_mem_map
  exact (a.tendsto_end _).disjoint (disjoint_nhds_nhds.mpr (mt Subtype.ext e)) (a.tendsto_end _)

end Family

end

/-! ## Compactness of the filled space -/

local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}
namespace Family
open PunctureFilling
variable (a : Family p Ω)

def inner (r : ℝ) : Set E := ⋃ i, a.chart i '' {w | ‖w.val‖ < r}

theorem inner_open (r : ℝ) : IsOpen (a.inner r) :=
  isOpen_iUnion fun i => (a.emb i).isOpenMap _ (isOpen_lt continuous_subtypeVal.norm continuous_const)

theorem outside_image {r : ℝ} (hr : 0 < r) :
    closure (p '' (a.inner r)ᶜ) ⊆ Ω := by
  intro z hz
  by_contra h
  have ht := (a.over ⟨z,h⟩).exhaust a.proj h hr
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually ht).exists
  obtain ⟨j,u,hu,rfl⟩ := hy x rfl
  exact hx (mem_iUnion.mpr ⟨⟨⟨z,h⟩,j⟩,u,hu,rfl⟩)

theorem compact : CompactSpace (PunctureFilling a.chart) := by
  apply PunctureFilling.compactSpace (r:=1/2) (by norm_num)
  exact (a.proj.compact_preimage (isClosed_closure.isCompact)
    (a.outside_image (r:=1/2) (by norm_num))).of_isClosed_subset
      (a.inner_open _).isClosed_compl (fun x hx => subset_closure (mem_image_of_mem _ hx))

end Family

end

/-! ## The complex structure at the added points -/

section
section
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}
namespace Family
open PunctureFilling
variable (a : Family p Ω)

def localFormula (i : a.Index) (w : ℂ) : B := (a.over i.1).f (w ^ a.degree i)

theorem formula_smooth (i : a.Index) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (a.localFormula i) :=
  (a.over i.1).smooth.comp (contDiff_id.pow (a.degree i)).contMDiff

theorem projects (i : a.Index) (w : 𝔻*) : p (a.chart i w) = a.localFormula i w :=
  (a.over i.1).power i.2 w

theorem manifold :
    letI := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
    letI := chartedSpace a.emb
    IsManifold 𝓘(ℂ) ω (PunctureFilling a.chart) := by
  let := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
  have : IsManifold 𝓘(ℂ) ω E := a.proj.localHomeo.isManifold_chartedSpaceComap
  apply PunctureFilling.isManifold a.emb
  intro i
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn_symm
  rw [a.proj.localHomeo.contMDiffOn_chartedSpaceComap_iff]
  refine ⟨(puncturedDiscChart (a.emb i)).continuousOn_symm,?_⟩
  rw [puncturedDiscChart_target]
  apply (a.formula_smooth i).contMDiffOn.congr
  intro w hw
  rw [comp_apply,puncturedDiscChart_symm_apply (a.emb i) ⟨w,hw⟩]
  exact a.projects i _

def completed : PunctureFilling a.chart → B := PunctureFilling.extend p a.value

theorem completed_incl (x : E) : a.completed (PunctureFilling.incl a.chart x) = p x := extend_incl _ _ _
theorem completed_center (i : a.Index) : a.completed (center a.chart i) = a.value i :=
  extend_center _ _ _

theorem completed_disc (i : a.Index) (w : Set.Elem (ball (0 : ℂ) 1)) :
    a.completed (disc a.chart i w) = a.localFormula i w := by
  by_cases hw : w.val = 0
  · have hw0 : w = 0 := Subtype.ext hw
    subst w
    rw [disc_zero,completed_center,localFormula,show ((0 : Set.Elem (ball (0 : ℂ) 1)) : ℂ) = 0
      from rfl,zero_pow (show a.degree i ≠ 0 from (a.over i.1).pos i.2)]
    exact (a.over i.1).zero.symm
  · let u : 𝔻* := ⟨w.val,w.property,hw⟩
    rw [disc_inclusion (φ:=a.chart) i u,completed_incl]
    exact a.projects i u

end Family

end

/-! ## Holomorphy and nonconstancy of the extended map -/

local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}
namespace Family
open PunctureFilling
variable (a : Family p Ω)

theorem chart_expression :
    letI := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
    letI := chartedSpace a.emb
    ∀ y : PunctureFilling a.chart, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
      (a.completed ∘ (chartAt ℂ y).symm) (chartAt ℂ y).target := by
  let := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
  let := chartedSpace a.emb
  have : IsManifold 𝓘(ℂ) ω E := a.proj.localHomeo.isManifold_chartedSpaceComap
  intro y
  induction y using PunctureFilling.induction with
  | incl x =>
    rw [chartAt_incl_target]
    have hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω p := a.proj.localHomeo.contMDiff_chartedSpaceComap
    apply (hp.comp_contMDiffOn (contMDiffOn_chart_symm (x:=x))).congr
    intro w _
    rw [comp_apply,chartAt_incl_symm_apply,completed_incl,comp_apply]
  | center i =>
    rw [chartAt_center_target]
    apply (a.formula_smooth i).contMDiffOn.congr
    intro w hw
    rw [comp_apply,chartAt_center_symm_apply a.emb i ⟨w,hw⟩,completed_disc]

theorem holomorphic :
    letI := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
    letI := chartedSpace a.emb
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a.completed := by
  let := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
  let := chartedSpace a.emb
  have : IsManifold 𝓘(ℂ) ω (PunctureFilling a.chart) := a.manifold
  suffices ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω a.completed from this.mdifferentiable (by simp)
  intro y
  have hy := mem_chart_source ℂ y
  have ht := (a.chart_expression y).contMDiffAt
    ((chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source hy))
  apply (ht.comp y (contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas y) hy)).congr_of_eventuallyEq
  filter_upwards [chart_source_mem_nhds ℂ y] with z hz
  simp only [comp_apply,(chartAt ℂ y).left_inv hz]

theorem nonconstant [Nonempty E] :
    ∃ x y, a.completed x ≠ a.completed y := by
  let x := Classical.arbitrary E
  obtain ⟨f,h0,hf,_⟩ := sphere_param (p x)
  have hu := a.proj.localHomeo.isOpenMap.isOpen_range
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), f w ∈ range p :=
    (hf.continuous.tendsto 0).eventually (hu.eventually_mem (h0.symm ▸ mem_range_self x))
  obtain ⟨w,⟨y,hy⟩,hw⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s:={(0 : ℂ)}ᶜ))).and
    self_mem_nhdsWithin).exists
  refine ⟨PunctureFilling.incl a.chart y,PunctureFilling.incl a.chart x,?_⟩
  rw [completed_incl,completed_incl,hy,← h0]
  exact fun he => hw (hf.injective he)

end Family

end

/-! ## Completion of a finite cover of the finitely punctured sphere -/

local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}
open RiemannSurface PunctureFilling

theorem Family.filled [ConnectedSpace E] [T2Space E] (a : Family p Ω) : Filled p Ω := by
  let Y := PunctureFilling a.chart
  let := a.proj.localHomeo.chartedSpaceComap (H:=ℂ)
  let := chartedSpace a.emb
  have : IsManifold 𝓘(ℂ) ω Y := a.manifold
  have : IsManifold 𝓘(ℂ) 1 Y := IsManifold.of_le le_top
  have : T2Space Y := a.t2
  have : CompactSpace Y := a.compact
  have : ConnectedSpace Y := PunctureFilling.connectedSpace
  let b : FiniteHolomorphicMap Y B := .ofMDifferentiable a.holomorphic a.nonconstant
  have he : ⇑b = a.completed := FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  refine ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,b,
    PunctureFilling.incl a.chart,isOpenEmbedding_incl a.cont,denseRange_incl,?_,?_,?_⟩
  · rw [compl_range_incl]
    exact finite_range _
  · intro x
    rw [he,a.completed_incl]
  · intro y hy
    induction y using PunctureFilling.induction with
    | incl x => exact mem_range_self _
    | center i =>
      rw [he,a.completed_center] at hy
      exact (i.1.property hy).elim

theorem filling : Filling := by
  intro E _ _ _ p Ω hp
  exact Family.filled ⟨hp,fun z => (ends_exist hp z.val).some⟩

end AWC.Surface
