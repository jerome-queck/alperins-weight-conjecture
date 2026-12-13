module

public import AWC.PunctureBasis
public import TauCeti.Geometry.Manifold.Connected

/-! # Analytic functions up to finitely many exceptional values form a domain on a region -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
variable {l : Filter ℂ} {U : Set ℂ}

def regularRing (l : Filter ℂ) : Subring (Germ l ℂ) where
  carrier := {x | ∃ f : ℂ → ℂ, (f : Germ l ℂ) = x ∧ ∀ᶠ z in l, AnalyticAt ℂ f z}
  zero_mem' := ⟨0,rfl,Eventually.of_forall fun _ => analyticAt_const⟩
  one_mem' := ⟨1,rfl,Eventually.of_forall fun _ => analyticAt_const⟩
  neg_mem' := by
    rintro x ⟨f,rfl,hf⟩
    exact ⟨-f,rfl,hf.mono fun _ h => h.neg⟩
  add_mem' := by
    rintro x y ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,rfl,(hf.and hg).mono fun _ h => h.1.add h.2⟩
  mul_mem' := by
    rintro x y ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,rfl,(hf.and hg).mono fun _ h => h.1.mul h.2⟩

theorem region_zero (ho : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ∀ᶠ z in region U, AnalyticAt ℂ f z) (hg : ∀ᶠ z in region U, AnalyticAt ℂ g z)
    (hp : f*g =ᶠ[region U] 0) :
    f =ᶠ[region U] 0 ∨ g =ᶠ[region U] 0 := by
  let T := {z | ¬ (z ∈ U → AnalyticAt ℂ g z)}
  have ht : T.Finite := eventually_cofinite.mp (eventually_inf_principal.mp hg)
  have ha : AnalyticOnNhd ℂ g (U \ T) := fun _ hz => (not_not.mp hz.2) hz.1
  have hn := isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E:=ℂ) (by simp [Complex.rank_real_complex]) ho hc ht.isClosed ht.isDiscrete
  have hw : ∀ᶠ z in region U, z ∈ U \ T :=
    (region_mem U).and (show ∀ᶠ z in region U, z ∉ T from (region_le U) ht.compl_mem_cofinite)
  refine or_iff_not_imp_left.mpr ?_
  intro h
  obtain ⟨z,hz,hf',hp',hw'⟩ := ((not_eventually.mp h).and_eventually
    (hf.and ((region_local ho hp).and hw))).exists
  have he : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [hp',hf'.continuousAt.eventually_ne hz] with w hm hne
    exact (mul_eq_zero.mp hm).resolve_left hne
  exact hw.mono fun w h' => ha.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hn hw' he h'

theorem regular_domain [NeBot (region U)] (ho : IsOpen U) (hc : IsPreconnected U) :
    IsDomain (regularRing (region U)) := by
  have : NoZeroDivisors (regularRing (region U)) := by
    constructor
    rintro ⟨x,⟨f,rfl,hf⟩⟩ ⟨y,⟨g,rfl,hg⟩⟩ h
    have he : (↑(f*g) : Germ (region U) ℂ) = ↑(0 : ℂ → ℂ) := congrArg Subtype.val h
    exact (region_zero ho hc hf hg (Germ.coe_eq.mp he)).imp
      (fun hh => Subtype.ext (Germ.coe_eq.mpr hh)) (fun hh => Subtype.ext (Germ.coe_eq.mpr hh))
  exact NoZeroDivisors.to_isDomain _

end AWC.Sphere
