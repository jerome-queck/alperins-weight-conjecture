module

public import AWC.SideLimits
public import TauCeti.Analysis.Normed.Module.Connected

/-! # Connected neighbourhoods on the punctured sphere -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
open scoped Classical
variable {q : Option ℂ} {U D B : Set ℂ} {f g : ℂ → ℂ}
open Metric

theorem around_connected (q : Option ℂ) : ConnectedBasis (around q) := by
  intro T ht
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp ((tendsto_unc q) ht)
  let B := ball (0 : ℂ) ε \ {0}
  have hc : IsPreconnected B :=
    (isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0:ℂ) hε).isPreconnected
  refine ⟨unc q '' B,?_,hc.image _ ?_,image_subset_iff.mpr hsub⟩
  · have hb : B ∈ 𝓝[≠] (0 : ℂ) := inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
    filter_upwards [(tendsto_loc q) hb] with z hz
    exact ⟨loc q z,hz,unc_loc _ _⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  cases q with
  | none => exact continuousAt_inv₀ hz.2
  | some c => exact continuousAt_id.add_const _

theorem region_local (ho : IsOpen U) {p : ℂ → Prop} (h : ∀ᶠ z in region U, p z) :
    ∀ᶠ z in region U, ∀ᶠ w in 𝓝 z, p w := by
  rw [region,eventually_inf_principal] at h ⊢
  have hc := (eventually_cofinite.mp h).isClosed.isOpen_compl
  filter_upwards [h] with z hz hu
  have hm := hc.mem_nhds (x:=z) (not_not.mpr hz)
  filter_upwards [hm,ho.mem_nhds hu] with w hw hu'
  exact (not_not.mp hw) hu'

theorem region_transfer (ho : IsOpen U) (he : f =ᶠ[region U] g)
    (ha : ∀ᶠ z in region U, AnalyticAt ℂ f z) :
    ∀ᶠ z in region U, DifferentiableAt ℂ g z := by
  filter_upwards [region_local ho he,ha] with z hz h using (h.congr hz).differentiableAt

theorem region_sup (h : ∀ᶠ z in cofinite, z ∈ U ∪ D) : region U ⊔ region D = cofinite := by
  rw [region,region,← inf_sup_left,sup_principal,inf_eq_left]
  exact le_principal_iff.mpr h

end AWC.Sphere
