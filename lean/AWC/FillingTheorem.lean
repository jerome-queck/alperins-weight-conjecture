module

public import AWC.CompletedMap

/-! # Completion of a finite cover of the finitely punctured sphere -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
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
