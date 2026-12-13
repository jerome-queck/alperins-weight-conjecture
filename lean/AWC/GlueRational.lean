module

public import AWC.PunctureBasis
public import AWC.GlobalRational

/-! # The only single-valued elements are in the base field -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
open scoped Classical
variable {V : Type} [Field V] [Algebra Base V] [FiniteDimensional Base V]
    {U D : Set ℂ} {b : Model V (region U)} {d : Model V (region D)}

theorem side_cluster {f : ℂ → ℂ} {x : V} (h : f =ᶠ[region U] b.val x) (q : Option ℂ) :
    {w | MapClusterPt w (side q U) f}.Finite := by
  apply ((b.restrict (side_region q U)).finite_values (side_le q U) x).subset
  intro w hw
  exact (h.filter_mono (side_region q U)).mapClusterPt_iff.mp hw

theorem glued_limit {f : ℂ → ℂ} (hc : ∀ᶠ z in cofinite, z ∈ U ∪ D)
    (hf : ∀ᶠ z in cofinite, DifferentiableAt ℂ f z) {x y : V}
    (hu : f =ᶠ[region U] b.val y) (hd : f =ᶠ[region D] d.val x) (q : Option ℂ) :
    HasLimit f (around q) := by
  apply finite_cluster (around_connected q) ((hf.filter_mono (around_le q)).mono
    fun _ hz => hz.continuousAt)
  apply ((side_cluster hu q).union (side_cluster hd q)).subset
  intro w hw
  change MapClusterPt w (around q) f at hw
  rw [← side_sup (hc.filter_mono (around_le q)),MapClusterPt,Filter.map_sup,clusterPt_sup] at hw
  exact hw

theorem glue_rational [NeBot (region D)] (ou : IsOpen U) (od : IsOpen D)
    (hc : ∀ᶠ z in cofinite, z ∈ U ∪ D) {x y : V}
    (he : b.val y =ᶠ[region (U ∩ D)] d.val x) :
    ∃ r : Base, algebraMap Base V r = x := by
  let f := merge U (b.val y) (d.val x)
  have hu : f =ᶠ[region U] b.val y := (region_mem U).mono fun _ hz => ite_eq_left hz
  have hd : f =ᶠ[region D] d.val x := by
    rw [EventuallyEq] at he ⊢
    apply eventually_inf_principal.mpr
    have he := eventually_inf_principal.mp he
    filter_upwards [he] with z hz hw
    exact ite_eq_right_iff.mpr fun h => hz ⟨h,hw⟩
  have hf : ∀ᶠ z in cofinite, DifferentiableAt ℂ f z := by
    rw [← region_sup hc,eventually_sup]
    exact ⟨region_transfer ou hu.symm (b.analytic y),region_transfer od hd.symm (d.analytic x)⟩
  obtain ⟨r,hr⟩ := global_rational hf (glued_limit hc hf hu hd)
  have hg : d.val (algebraMap Base V r) =ᶠ[region D] d.val x :=
    (d.scalar r).trans ((hr.filter_mono (region_le D)).symm.trans hd)
  exact ⟨r,d.toValues.germ.injective (Germ.coe_eq.mpr hg)⟩

end AWC.Sphere
