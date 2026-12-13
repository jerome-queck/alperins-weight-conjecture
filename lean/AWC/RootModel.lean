module

public import AWC.SphereSpecialization
public import AWC.StripDomain
public import AWC.AnalyticModel

/-! # Realizing a primitive extension by a branch of its primitive element -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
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
