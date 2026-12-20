-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PrescribedPole
public import AWC.SpherePoint
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.RingTheory.Valuation.ToAdditive
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Generator

/-! # Meromorphic functions with exactly one pole separate points -/

@[expose] public section
noncomputable section
namespace AWC.Surface

section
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

end

/-! ## Evaluation of meromorphic functions gives places above unmarked points -/

open Function Module Set TauCeti RiemannSurface MeromorphicFunction OnePoint AWC.Sphere
open scoped Manifold Topology
variable {X H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [Group H] [Finite H]
local notation "M" => MeromorphicFunction X

omit [T2Space X] [CompactSpace X] in
theorem finite_at {x : X} {f : M} :
    f ∈ (order x).expNeg.valuationSubring ↔ f x ≠ ∞ := by
  rw [Valuation.mem_valuationSubring_iff, AddValuation.expNeg_le_one_iff, order_nonneg_iff]

variable (hf : IsFunctionField ℂ (MeromorphicFunction X))

def placeAt (hf : IsFunctionField ℂ M) (x : X) : Place ℂ M :=
  Place.ofValuationSubring (A := (order x).expNeg.valuationSubring) hf
    (fun c => finite_at.mpr (by simp)) (by
      obtain ⟨f,h⟩ := single_pole x
      intro e
      exact (finite_at.mp (show f ∈ (order x).expNeg.valuationSubring by rw [e]; trivial))
        ((h x).mpr rfl))

theorem mem_placeAt {x : X} {f : M} :
    f ∈ (placeAt hf x).integers ↔ f x ≠ ∞ := by
  rw [placeAt,Place.integers_ofValuationSubring,finite_at]

theorem placeAt_lt {x : X} {f : M} (hz : f x = ((0:ℂ) : OnePoint ℂ)) :
    (placeAt hf x).valuation f < 1 := by
  have hv : (placeAt hf x).valuation.IsEquiv (order x).expNeg := by
    rw [Valuation.isEquiv_iff_valuationSubring, ← Place.integers_def, placeAt,
      Place.integers_ofValuationSubring]
  rwa [hv.lt_one_iff_lt_one, AddValuation.expNeg_lt_one_iff, order_pos_iff]

def pull (b : FiniteHolomorphicMap X (OnePoint ℂ)) : Base →ₐ[ℂ] M :=
  (MeromorphicFunction.comap b b.holomorphic b.nonconstant).comp ratFuncEquiv.toAlgHom

omit [T2Space X] [CompactSpace X] in
theorem pull_apply (b : FiniteHolomorphicMap X (OnePoint ℂ)) (r : Base) (x : X) :
    pull b r x = ratFuncEquiv r (b x) := by
  rw [pull, AlgHom.comp_apply, MeromorphicFunction.comap_apply]
  rfl

variable [Algebra Base (MeromorphicFunction X)] [IsScalarTower ℂ Base (MeromorphicFunction X)]
    [FiniteDimensional Base (MeromorphicFunction X)]
    {b : FiniteHolomorphicMap X (OnePoint ℂ)}

theorem over (hb : algebraMap Base M = (pull b).toRingHom) {x : X} {z : ℂ}
    (hx : b x = z) : (placeAt hf x).restrict ℂ Base = point (Option.some z) := by
  rw [point_iff,Place.valuation_lt_one_iff_ord_pos _ (param_ne _),← Place.ord_algebraMap_pos_iff]
  have hne := (map_ne_zero (algebraMap Base M)).mpr (param_ne (Option.some z))
  refine (Place.valuation_lt_one_iff_ord_pos _ hne).mp (placeAt_lt hf ?_)
  rw [hb]
  change pull b (param (Option.some z)) x = _
  rw [param,map_sub,AlgHom.commutes]
  have h : pull b RatFunc.X x = z := by rw [pull_apply,ratFuncEquiv_X,coordinate_apply,hx]
  simpa using sub_apply_of_eq_coe h (show algebraMap ℂ M z x = z by simp)

end AWC.Surface
