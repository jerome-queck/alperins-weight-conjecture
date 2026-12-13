module

public import AWC.AlgebraicLimit
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Extending a bounded branch and dividing a vanishing branch by the coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Bornology (cobounded)
open scoped Classical
variable {l m : Filter ℂ} {f : ℂ → ℂ} {c : ℂ} {q : Option ℂ}

theorem HasLimit.force [m.NeBot] (h : HasLimit f l) (hm : m ≤ l)
    (ht : Tendsto f m (𝓝 c)) : Tendsto f l (𝓝 c) := by
  rcases h with ⟨a,ha⟩|ha
  · rw [tendsto_nhds_unique ht (ha.mono_left hm)]
    exact ha
  exact ((tendsto_inf.mpr ⟨ht,ha.mono_left hm⟩).neBot.ne
    (disjoint_iff.mp (Metric.disjoint_nhds_cobounded c))).elim

theorem analytic_fill {a : ℂ} (h : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (ht : Tendsto f (𝓝[≠] a) (𝓝 c)) : AnalyticAt ℂ (update f a c) a := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (continuousAt_update_same.mpr ht)
  filter_upwards [self_mem_nhdsWithin,h] with z hz hd
  exact hd.congr_of_eventuallyEq ((eventually_ne_nhds hz).mono fun w hw => update_of_ne hw _ _)

theorem meromorphic_fill {a : ℂ} (h : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (ht : HasLimit f (𝓝[≠] a)) : MeromorphicAt f a := by
  have hf {g : ℂ → ℂ} {w : ℂ} (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z)
      (hw : Tendsto g (𝓝[≠] a) (𝓝 w)) : MeromorphicAt g a := by
    apply (analytic_fill hd hw).meromorphicAt.congr
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact update_of_ne hz _ _
  rcases ht with ⟨c,hc⟩|ht
  · exact hf h hc
  apply MeromorphicAt.inv_iff.mp
  apply hf _ (tendsto_inv₀_cobounded.comp ht)
  have hn : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 :=
    (ht.mono_right (Bornology.le_cofinite ℂ)).eventually (show ∀ᶠ z : ℂ in cofinite, z ≠ 0 by simp [eventually_cofinite])
  filter_upwards [h,hn] with z hz hnz using hz.inv hnz

theorem near_unc (h : ∀ᶠ z in around q, DifferentiableAt ℂ f z) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (f ∘ unc q) z := by
  filter_upwards [(tendsto_unc q).eventually h,self_mem_nhdsWithin] with z hz hn
  apply DifferentiableAt.comp z hz
  cases q with
  | some c => exact differentiableAt_id.add_const c
  | none => exact differentiableAt_id.inv hn

theorem vanishing_ratio (h : ∀ᶠ z in around q, DifferentiableAt ℂ f z)
    (ht : Tendsto f (around q) (𝓝 0)) :
    ∃ c : ℂ, Tendsto (fun z => f z / loc q z) (around q) (𝓝 c) := by
  have hd := (analytic_fill (near_unc h) (tendsto_around_iff.mp ht)).differentiableAt
  refine ⟨_,tendsto_around_iff.mpr (hd.hasDerivAt.tendsto_slope.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [slope_def_field,update_of_ne (show z ≠ 0 from hz)]

end AWC.Sphere
