-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import AWC.PunctureBasis
public import AWC.QuadraticPoints

/-! # A single-valued branch with limits at all punctures is rational -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

section
section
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

end

/-! ## The only single-valued elements are in the base field -/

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

end

/-! ## A local test for generation of inertia -/

section
open Arithmetic Subgroup
variable {V : Type} [Field V] [Algebra Base V] [Algebra ℂ V] [IsScalarTower ℂ Base V]
    [FiniteDimensional Base V] {q : Option ℂ} {P : Place ℂ V} {g : Gal(V/Base)}

theorem inertia_norm (hg : g ∈ inertia Base P) :
    ∃ x : V, x ≠ 0 ∧ g x = x ∧ P.ord x = Nat.card (zpowers g) := by
  classical
  obtain ⟨u,hu⟩ := P.ord_surjective 1
  have hn : u ≠ 0 := by rintro rfl;rw [Place.ord_zero] at hu;exact zero_ne_one hu
  let _ := Fintype.ofFinite (zpowers g)
  have hh (σ : zpowers g) : P.ord (σ.val u) = 1 := by
    have hfix : σ.val ∈ inertia Base P := (zpowers_le.mpr hg) σ.property
    rw [Place.ord_def,(inertia_iff.mp hfix).1,← Place.ord_def,hu]
  have he (σ : zpowers g) : σ.val u ≠ 0 := (_root_.map_ne_zero _).mpr hn
  refine ⟨∏ σ : zpowers g, σ.val u,Finset.prod_ne_zero_iff.mpr (fun σ _ => he σ),?_,?_⟩
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g,mem_zpowers g⟩ : zpowers g)) _ _ fun _ => rfl
  rw [P.ord_prod _ (fun σ _ => he σ)]
  simp [hh,Nat.card_eq_fintype_card]

theorem inertia_by_division [IsGalois Base V] (hp : P.restrict ℂ Base = point q)
    (hg : g ∈ inertia Base P)
    (hd : ∀ x, g x = x → P.valuation x < 1 →
      P.valuation (x / algebraMap Base V (param q)) ≤ 1) :
    inertia Base P = zpowers g := by
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hg)
  obtain ⟨x,hx,hfix,ho⟩ := inertia_norm hg
  have hv : P.valuation x < 1 := (P.valuation_lt_one_iff_ord_pos hx).mpr
    (by rw [ho];exact_mod_cast Nat.card_pos)
  have h := P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr (hd x hfix hv))
  rw [P.ord_div hx ((_root_.map_ne_zero _).mpr (param_ne q)),Place.ord_algebraMap_restrict ℂ Base P,
    hp,param_ord,mul_one,ho] at h
  rw [inertia_card]
  omega

/-! ## Changes of branches across a cut and the corresponding stabilizer -/

section
variable {U D : Set ℂ} {b : Model V (side q U)} {d : Model V (side q D)}
    {k k' : Gal(V/Base)}

def Edge (b : Model V (side q U)) (d : Model V (side q D)) (k : Gal(V/Base)) : Prop :=
  ∃ r : Filter ℂ, r.NeBot ∧ r ≤ side q U ∧ r ≤ side q D ∧ ∀ x, d.val x =ᶠ[r] b.val (k x)

variable [NeBot (side q U)] [NeBot (side q D)]

omit [Algebra ℂ V] [IsScalarTower ℂ Base V] in
theorem Edge.tends (h : Edge b d k) (hu : ConnectedBasis (side q U))
    (hd : ConnectedBasis (side q D)) (x : V) (w : ℂ) :
    Tendsto (d.val x) (side q D) (𝓝 w) ↔ Tendsto (b.val (k x)) (side q U) (𝓝 w) := by
  obtain ⟨r,_,hr,ht,he⟩ := h
  exact ⟨fun hx => (b.limits (side_le _ _) hu _).force hr ((hx.mono_left ht).congr' (he x)),
    fun hx => (d.limits (side_le _ _) hd _).force ht ((hx.mono_left hr).congr' (he x).symm)⟩

theorem Edge.inertia (h : Edge b d k) (h' : Edge b d k')
    (hu : ConnectedBasis (side q U)) (hd : ConnectedBasis (side q D))
    (hp : d.toValues.AtPlace P) : k⁻¹ * k' ∈ Arithmetic.inertia Base P := by
  have hg (x : V) : P.valuation ((k⁻¹ * k') x) ≤ 1 ↔ P.valuation x ≤ 1 := by
    rw [hp,hp]
    refine exists_congr fun w => ?_
    rw [h.tends hu hd,h'.tends hu hd x]
    change Tendsto (b.val (k (k.symm (k' x)))) _ _ ↔ _
    rw [k.apply_symm_apply]
  have hf : IsFunctionField ℂ V := (IsFunctionField.ratFunc ℂ).finite_extension
  rw [inertia_stab hf,MulAction.mem_stabilizer_iff]
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_smul_iff,Place.mem_integers_iff,Place.mem_integers_iff,
    ← hg ((k⁻¹ * k').symm x),AlgEquiv.apply_symm_apply]

end

/-! ## The jump between the two transitions generates inertia -/

variable {U D : Set ℂ} {b : Model V (side q U)} {d : Model V (side q D)}
    {k k' : Gal(V/Base)}
open scoped Classical
variable [NeBot (side q U)] [NeBot (side q D)] [IsGalois Base V]

theorem Edge.generates (h : Edge b d k) (h' : Edge b d k')
    (hu : ConnectedBasis (side q U)) (hd : ConnectedBasis (side q D))
    (ou : IsOpen U) (od : IsOpen D) (hc : ∀ᶠ z in around q, z ∈ U ∪ D)
    (he : ∀ x, k x = k' x → b.val (k x) =ᶠ[side q (U ∩ D)] d.val x) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point q ∧ Arithmetic.inertia Base P = zpowers (k⁻¹ * k') := by
  obtain ⟨P,hp,hq⟩ := d.above (side_le _ _) hd
  refine ⟨P,hq,inertia_by_division hq (h.inertia h' hu hd hp) ?_⟩
  intro x hx hv
  have he' : k x = k' x := by
    rw [← hx]
    change k (k.symm (k' x)) = k' (k.symm (k' x))
    rw [k.apply_symm_apply,show k.symm (k' x) = x from hx]
  have hl := he x he'
  have ht := hp.zero.mp hv
  have hf := merge_diff ou od hc hl
    ((b.analytic (k x)).mono fun _ hz => hz.differentiableAt)
    ((d.analytic x).mono fun _ hz => hz.differentiableAt)
  have hm := merge_tends hc hl ((h.tends hu hd x _).mp ht) ht
  obtain ⟨c,hr⟩ := vanishing_ratio hf hm
  apply (hp _).mpr
  refine ⟨c,(hr.mono_left (side_le q D)).congr' ?_⟩
  exact ((merge_right hl).div (d.parameter (side_le q D)).symm).trans
    (d.toValues.div x _).symm

omit [NeBot (side q D)] in
theorem no_cut (b : Model V (side q U)) (hu : ConnectedBasis (side q U))
    (ou : IsOpen U) (hc : U ∈ around q) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point q ∧ Arithmetic.inertia Base P = ⊥ := by
  have h : Edge b b 1 := ⟨side q U,inferInstance,le_rfl,le_rfl,fun _ => .rfl⟩
  simpa only [inv_one,mul_one,zpowers_one_eq_bot] using h.generates h hu hu ou ou
    (by rw [Set.union_self]; exact hc) (fun _ _ => .rfl)

end

/-! ## An ordered system of cuts on the complex sphere -/

open Set
variable {n : ℕ}

/-- The last step joins the last strip back to the first, at infinity. -/
def advance : Fin (n+1) → Fin (n+1) := Fin.snoc (α:=fun _ => Fin (n+1)) Fin.succ 0

@[simp] theorem advance_cast (i : Fin n) : advance i.castSucc = i.succ := Fin.snoc_castSucc _ _ _
@[simp] theorem advance_last (n : ℕ) : advance (Fin.last n) = 0 := Fin.snoc_last _ _

structure Cuts (n : ℕ) where
  q : Fin (n+1) → Option ℂ
  U : Set ℂ
  D : Set ℂ
  strip : Fin (n+1) → Set ℂ
  distinct : Injective q
  infinity : q (Fin.last n) = none
  openU : IsOpen U
  openD : IsOpen D
  plane : ∀ z, z ∈ U ∪ D ↔ some z ∉ range q
  overlap : ∀ z, z ∈ U ∩ D ↔ ∃ i, z ∈ strip i
  conU : ∀ i, ConnectedBasis (side (q i) U)
  conD : ∀ i, ConnectedBasis (side (q i) D)
  left : ∀ i, (side (q i) (strip i)).NeBot
  right : ∀ i, (side (q i) (strip (advance i))).NeBot
  near : ∀ i, ∀ᶠ z in side (q i) (U ∩ D), z ∈ strip i ∨ z ∈ strip (advance i)

namespace Cuts
variable (s : Cuts n)

theorem cofinite : ∀ᶠ z in Filter.cofinite, z ∈ s.U ∪ s.D := by
  rw [eventually_cofinite]
  simp only [s.plane,not_not]
  exact (finite_range s.q).preimage (show Injective (@some ℂ) from Option.some_injective _).injOn

theorem strip_le (i : Fin (n+1)) : s.strip i ⊆ s.U ∩ s.D :=
  fun _ hz => (s.overlap _).mpr ⟨_,hz⟩

theorem neU (i : Fin (n+1)) : (side (s.q i) s.U).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_left))

theorem neD (i : Fin (n+1)) : (side (s.q i) s.D).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_right))

theorem ne_region : (region s.D).NeBot := (s.neD 0).mono (side_region _ _)

end Cuts

variable {J : Type*} [Group J]

def jump (k : Fin (n+1) → J) (i : Fin (n+1)) := (k i)⁻¹ * k (advance i)

theorem telescope (k : Fin (n+1) → J) :
    (List.ofFn fun i : Fin n => (k i.castSucc)⁻¹ * k i.succ).prod = (k 0)⁻¹ * k (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    simp only [Fin.castSucc_zero,Fin.castSucc_succ]
    rw [ih (fun i => k i.succ)]
    simp [← mul_assoc]

theorem jump_prod (k : Fin (n+1) → J) : (List.ofFn (jump k)).prod = 1 := by
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  simp only [jump,advance_cast,advance_last,telescope]
  group

end AWC.Sphere
