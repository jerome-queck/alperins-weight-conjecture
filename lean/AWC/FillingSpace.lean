module

public import AWC.LocalDiscs
public import TauCeti.Topology.PunctureFilling

/-! # Separating the ends of a finite cover of a punctured sphere -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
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
end AWC.Surface
