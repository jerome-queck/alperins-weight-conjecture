module

public import AWC.PrescribedPole

/-! # Meromorphic functions with exactly one pole separate points -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TopologicalSpace Metric TauCeti RiemannSurface IsManifold
open scoped Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
open Filter Bornology
open scoped Classical
open OnePoint MeromorphicFunction
variable [T2Space X] [CompactSpace X]

theorem single_pole (a : X) : ∃ f : MeromorphicFunction X, ∀ x, f x = ∞ ↔ x = a := by
  obtain ⟨ι,hι,s,hs⟩ := disc_refinement a
  obtain ⟨F,hF,ha,ht⟩ := s.corrected a hs
  have hd {x : X} (hx : x ≠ a) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x :=
    hF.mdifferentiableAt (isOpen_compl_singleton.mem_nhds hx)
  have hm (x : X) : RiemannSurface.MeromorphicAt F x := by
    by_cases hx : x = a
    · rwa [hx]
    exact meromorphicAt_of_eventually_mdifferentiableAt
      ((eventually_ne_nhds hx).mono fun _ h => hd h)
  let _ : Nonempty X := ⟨a⟩
  refine ⟨ofMeromorphic hm,fun x => ?_⟩
  by_cases hx : x = a
  · subst x
    refine iff_of_true ?_ rfl
    rw [coe_ofMeromorphic]
    apply sphereMap_eq_of_tendsto
    rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact] at ht
    exact OnePoint.tendsto_coe_infty.comp ht
  rw [ofMeromorphic_apply_of_continuousAt hm (hd hx).continuousAt]
  exact iff_of_false (OnePoint.coe_ne_infty _) hx

theorem separates {x y : X} (h : x ≠ y) :
    ∃ f : MeromorphicFunction X, f x ≠ f y := by
  obtain ⟨f,hf⟩ := single_pole x
  exact ⟨f,fun e => h ((hf y).mp (e.symm.trans ((hf x).mpr rfl))).symm⟩

end AWC.Surface
