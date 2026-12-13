module

public import AWC.FillingCompact
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Instances.PunctureFilling
public import TauCeti.Geometry.Manifold.Complex.Chart

/-! # The complex structure at the added points -/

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
end AWC.Surface
