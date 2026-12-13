module

public import AWC.FillingManifold

/-! # Holomorphy and nonconstancy of the extended map -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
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
end AWC.Surface
