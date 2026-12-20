-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PunctureBasis
public import TauCeti.Geometry.Manifold.Connected
public import AWC.AnalyticRoot

/-! # Analytic functions up to finitely many exceptional values form a domain on a region -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

section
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

end

/-! ## Realizing a primitive extension by a branch of its primitive element -/

variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
open Set IntermediateField
variable {U : Set ℂ}

def scalars (U : Set ℂ) : Base →+* regularRing (region U) :=
  (Values.rational.restrict (region_le U)).germ.codRestrict _
    (fun x => ⟨rv x,rfl,(rv_analytic x).filter_mono (region_le U)⟩)

theorem from_regular (h : V →+* regularRing (region U))
    (hh : ∀ x, h (algebraMap Base V x) = scalars U x) : Nonempty (Model V (region U)) := by
  have hval (x : V) : ∃ f : ℂ → ℂ, (f : Germ (region U) ℂ) = (h x).1 ∧
      ∀ᶠ z in region U, AnalyticAt ℂ f z := (h x).2
  choose f hf ha using hval
  exact ⟨{
    val := f
    zero := Germ.coe_eq.mp (by rw [hf,map_zero];rfl)
    one := Germ.coe_eq.mp (by rw [hf,map_one];rfl)
    add x y := Germ.coe_eq.mp (show (↑(f (x+y)) : Germ (region U) ℂ) = ↑(f x) + ↑(f y) by
      rw [hf,map_add,hf,hf];rfl)
    mul x y := Germ.coe_eq.mp (show (↑(f (x*y)) : Germ (region U) ℂ) = ↑(f x) * ↑(f y) by
      rw [hf,map_mul,hf,hf];rfl)
    scalar x := Germ.coe_eq.mp (by rw [hf,hh];rfl)
    analytic := ha }⟩

theorem root_germ (p : Base[X]) {g : ℂ → ℂ}
    (hr : ∀ z ∈ U, (spec p z).IsRoot (g z)) :
    eval₂ (Values.rational.restrict (region_le U)).germ
      (↑g : Germ (region U) ℂ) p = 0 := by
  rw [eval₂_eq_sum_range]
  let t (i : ℕ) (z : ℂ) := rv (p.coeff i) z * g z ^ i
  change (∑ i ∈ Finset.range (p.natDegree+1), Germ.coeRingHom (region U) (t i)) = _
  rw [← map_sum]
  apply Germ.coe_eq.mpr
  filter_upwards [region_mem U] with z hz
  have h := hr z hz
  simp only [Polynomial.IsRoot.def,spec,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at h
  simpa only [Finset.sum_apply,t,Pi.zero_apply] using h

theorem model_of_root (x : V) (hx : Base⟮x⟯ = ⊤) (hi : IsIntegral Base x)
    {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g U)
    (hr : ∀ z ∈ U, (spec (minpoly Base x) z).IsRoot (g z)) :
    Nonempty (Model V (region U)) := by
  let e := ((adjoinRootEquivAdjoin Base hi).trans
    ((equivOfEq hx).trans topEquiv)).symm
  let y : regularRing (region U) := ⟨↑g,⟨g,rfl,(region_mem U).mono ha⟩⟩
  have he : eval₂ (scalars U) y (minpoly Base x) = 0 := by
    apply (regularRing (region U)).subtype_injective
    rw [hom_eval₂,map_zero]
    exact root_germ _ hr
  refine from_regular ((AdjoinRoot.lift (scalars U) y he).comp e.toRingEquiv.toRingHom) ?_
  intro a
  change AdjoinRoot.lift _ _ he (e (algebraMap Base V a)) = _
  rw [e.commutes]
  exact AdjoinRoot.lift_of he

end AWC.Sphere
