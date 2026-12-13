module

public import AWC.SideLimits
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

/-! # A single-valued branch with limits at all punctures is rational -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open OnePoint TauCeti.RiemannSurface.MeromorphicFunction

theorem global_rational {f : ℂ → ℂ} (hf : ∀ᶠ z in cofinite, DifferentiableAt ℂ f z)
    (ht : ∀ q, HasLimit f (around q)) : ∃ x : Base, f =ᶠ[cofinite] rv x := by
  let F := f ∘ (affineChart : OnePoint ℂ → ℂ)
  have hm (w : OnePoint ℂ) : RiemannSurface.MeromorphicAt F w := by
    rw [RiemannSurface.meromorphicAt_def]
    induction w using OnePoint.rec with
    | infty =>
      rw [chartAt_infty,invChart_infty]
      unfold F
      rw [Function.comp_assoc,affineChart_comp_invChart_symm]
      apply meromorphic_fill (near_unc (q:=none) (hf.filter_mono (around_le none)))
      have h := ht none
      unfold HasLimit at h
      simp_rw [tendsto_around_iff] at h
      exact h
    | coe w =>
      rw [chartAt_coe,affineChart_coe]
      have he : F ∘ affineChart.symm = f := by ext; simp [F]
      rw [he]
      exact meromorphic_fill (hf.filter_mono (around_le (Option.some w))) (ht (Option.some w))
  obtain ⟨x,hx⟩ := ratFuncEquiv.surjective (ofMeromorphic hm)
  refine ⟨x,?_⟩
  filter_upwards [hf,regular_denom x] with z hz hd
  have hs : ContinuousAt F (z : OnePoint ℂ) := by
    apply ContinuousAt.comp _ (affineChart.continuousAt (by simp))
    rw [affineChart_coe]
    exact hz.continuousAt
  have hv := ofMeromorphic_apply_of_continuousAt hm hs
  rw [← hx,ratFuncEquiv_apply_coe x hd] at hv
  exact OnePoint.coe_injective (by simpa only [F,Function.comp_apply,affineChart_coe,rv] using hv.symm)

end AWC.Sphere
