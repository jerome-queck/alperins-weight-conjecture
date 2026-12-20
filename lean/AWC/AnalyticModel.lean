-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.LimitRing
public import TauCeti.Topology.Continuum
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Finitely many possible limits force a single limit on a connected side -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

section
section
open Set OnePoint
variable {l : Filter ℂ}

def ConnectedBasis (l : Filter ℂ) : Prop :=
  ∀ U ∈ l, ∃ B ∈ l, IsPreconnected B ∧ B ⊆ U

theorem ConnectedBasis.cluster {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (h : ConnectedBasis l) {f : ℂ → X} (hf : ∀ᶠ z in l, ContinuousAt f z) :
    IsPreconnected {x | MapClusterPt x l f} := by
  let I := {S : Set ℂ // S ∈ l ∧ IsPreconnected S ∧ ContinuousOn f S}
  have refine_mem (U : Set ℂ) (hu : U ∈ l) : ∃ S : I, S.val ⊆ U := by
    obtain ⟨B,hb,hc,hs⟩ := h _ (inter_mem hu hf)
    exact ⟨⟨B,hb,hc,fun z hz => (hs hz).2.continuousWithinAt⟩,fun z hz => (hs hz).1⟩
  have hb : l.HasBasis (fun _ : I => True) Subtype.val := by
    refine hasBasis_iff.mpr fun U => ⟨fun hu => ?_,?_⟩
    · obtain ⟨S,hs⟩ := refine_mem U hu
      exact ⟨S,trivial,hs⟩
    rintro ⟨S,_,hs⟩
    exact mem_of_superset S.property.1 hs
  have he : {x | MapClusterPt x l f} = ⋂ S : I, closure (f '' S.val) := by
    ext x
    simp only [Set.mem_ofPred_eq,MapClusterPt,(hb.map f).clusterPt_iff_forall_mem_closure,
      true_implies,mem_iInter]
  rw [he]
  have : Nonempty I := (refine_mem univ univ_mem).nonempty
  refine isPreconnected_iInter_of_directed ?_ (fun _ => isClosed_closure.isCompact)
    (fun S => (S.property.2.1.image f S.property.2.2).closure)
  intro i j
  obtain ⟨k,hk⟩ := refine_mem _ (inter_mem i.property.1 j.property.1)
  exact ⟨k,closure_mono (image_mono (hk.trans inter_subset_left)),
    closure_mono (image_mono (hk.trans inter_subset_right))⟩

theorem finite_cluster [l.NeBot] {f : ℂ → ℂ} (h : ConnectedBasis l)
    (hf : ∀ᶠ z in l, ContinuousAt f z)
    (hc : {w : ℂ | MapClusterPt w l f}.Finite) : HasLimit f l := by
  let F := fun z => (f z : OnePoint ℂ)
  have ht : IsPreconnected {w | MapClusterPt w l F} :=
    h.cluster (hf.mono fun z hz => continuous_coe.continuousAt.comp hz)
  have hs : {w | MapClusterPt w l F}.Finite := by
    apply ((hc.image ((↑) : ℂ → OnePoint ℂ)).insert ∞).subset
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact mem_insert _ _
    | coe w =>
      refine Or.inr ⟨w,?_,rfl⟩
      apply mapClusterPt_iff_frequently.mpr
      intro s hs
      rw [← OnePoint.comap_coe_nhds w] at hs
      obtain ⟨U,hU,hu⟩ := hs
      exact (mapClusterPt_iff_frequently.mp hw U hU).mono fun z hz => hu hz
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_mapClusterPt (u:=F) (f:=l) (by simp)
  have hm : Tendsto f l (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 w)) :=
    tendsto_comap_iff.mpr (tendsto_nhds_of_unique_mapClusterPt
      fun x hx => ht.isDiscrete_iff_subsingleton.mp hs.isDiscrete hx hw)
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.comap_coe_nhds_infty,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] at hm
    exact Or.inr hm
  | coe w =>
    rw [OnePoint.comap_coe_nhds] at hm
    exact Or.inl ⟨w,hm⟩

end

/-! ## Analytic branches of an extension of the rational function field -/

variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}

structure Model (V : Type) [Field V] [Algebra Base V] (l : Filter ℂ) extends Values V l where
  scalar : ∀ x : Base, val (algebraMap Base V x) =ᶠ[l] rv x
  analytic : ∀ x, ∀ᶠ z in l, AnalyticAt ℂ (val x) z

namespace Model
variable (b : Model V l)

def restrict (h : m ≤ l) : Model V m where
  toValues := b.toValues.restrict h
  scalar x := (b.scalar x).filter_mono h
  analytic x := (b.analytic x).filter_mono h

theorem sum {ι : Type} (s : Finset ι) (f : ι → V) :
    b.val (∑ i ∈ s, f i) =ᶠ[l] fun z => ∑ i ∈ s, b.val (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact b.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (b.add _ _).trans (EventuallyEq.rfl.add ih)

theorem sum_eval (x : V) (p : Base[X]) :
    b.val (aeval x p) =ᶠ[l] fun z =>
      ∑ i ∈ Finset.range (p.natDegree+1), rv (p.coeff i) z * (b.val x z)^i := by
  rw [aeval_eq_sum_range]
  refine (b.sum _ _).trans ?_
  have h (i : ℕ) : b.val (p.coeff i • x^i) =ᶠ[l] rv (p.coeff i) * (b.val x)^i := by
    rw [Algebra.smul_def]
    exact (b.mul _ _).trans ((b.scalar _).mul (b.toValues.pow _ _))
  filter_upwards [(Finset.range (p.natDegree+1)).eventually_all.mpr (fun i _ => h i)] with z hz
  exact Finset.sum_congr rfl hz

theorem constants [Algebra ℂ V] [IsScalarTower ℂ Base V] (c : ℂ) :
    b.val (algebraMap ℂ V c) =ᶠ[l] fun _ => c := by
  rw [IsScalarTower.algebraMap_apply ℂ Base V]
  exact (b.scalar _).trans (EventuallyEq.of_eq (rv_const c))

theorem parameter (hq : l ≤ around q) :
    b.val (algebraMap Base V (param q)) =ᶠ[l] loc q :=
  (b.scalar _).trans ((rv_param q).filter_mono (hq.trans (around_le q)))

theorem param_tends (hq : l ≤ around q) :
    Tendsto (b.val (algebraMap Base V (param q))) l (𝓝 0) :=
  ((param_limit q).mono_left hq).congr' (b.scalar _).symm

end Model

end

/-! ## An algebraic branch has a limit on a connected side of a puncture -/

section
variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
namespace Model
variable (b : Model V l)

theorem cluster_root (hq : l ≤ around q) {x : V} {p : Base[X]} (hp : aeval x p = 0)
    {c : ℕ → ℂ} (hc : ∀ i, Tendsto (rv (p.coeff i)) (around q) (𝓝 (c i)))
    {w : ℂ} (hw : MapClusterPt w l (b.val x)) :
    (∑ i ∈ Finset.range (p.natDegree+1), c i * w ^ i) = 0 := by
  let m := comap (b.val x) (𝓝 w) ⊓ l
  have : m.NeBot := neBot_inf_comap_iff_map'.mpr hw
  have hm : m ≤ l := inf_le_right
  have hx : Tendsto (b.val x) m (𝓝 w) := tendsto_iff_comap.mpr inf_le_left
  have ht : Tendsto (fun z => ∑ i ∈ Finset.range (p.natDegree+1),
      rv (p.coeff i) z * (b.val x z)^i) m
      (𝓝 (∑ i ∈ Finset.range (p.natDegree+1), c i * w^i)) :=
    tendsto_finsetSum _ fun i _ => ((hc i).mono_left (hm.trans hq)).mul (hx.pow i)
  have hh := b.sum_eval x p
  rw [hp] at hh
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' ((b.zero.symm.trans hh).filter_mono hm))

variable [FiniteDimensional Base V]

theorem finite_values (hq : l ≤ around q) (x : V) : {w | MapClusterPt w l (b.val x)}.Finite := by
  obtain ⟨u,d,hd,hu,_⟩ := (point q).valuation.exists_C_mul_coeff_eq_one
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R:=Base) x))
  let p := C u * minpoly Base x
  have hp : aeval x p = 0 := by rw [show p = _ from rfl,map_mul,minpoly.aeval,mul_zero]
  have hlim : ∀ i, ∃ v : ℂ, Tendsto (rv (p.coeff i)) (around q) (𝓝 v) :=
    fun i => rv_bounded (hu i)
  choose c hc using hlim
  let I := Finset.range (p.natDegree+1)
  let P := ∑ i ∈ I, C (c i) * X^i
  have hid : d ∈ I := by
    rw [show I = _ from rfl,Finset.mem_range,Nat.lt_succ_iff]
    exact le_of_not_gt fun hh => one_ne_zero (hd.symm.trans (coeff_eq_zero_of_natDegree_lt hh))
  have h1 : c d = 1 := by
    apply tendsto_nhds_unique (hc d)
    rw [show p.coeff d = 1 from hd]
    exact tendsto_const_nhds.congr' (Values.rational.one.symm.filter_mono (around_le q))
  have hn : P ≠ 0 := by
    intro he
    have hh := congrArg (fun f : ℂ[X] => f.coeff d) he
    simp [P,hid,h1] at hh
  apply (finite_setOfPred_isRoot hn).subset
  intro w hw
  change P.eval w = 0
  simpa [P,I,eval_finsetSum] using b.cluster_root hq hp hc hw

theorem limits [l.NeBot] (hq : l ≤ around q) (h : ConnectedBasis l) (x : V) :
    HasLimit (b.val x) l :=
  finite_cluster h ((b.analytic x).mono fun _ hz => hz.continuousAt) (b.finite_values hq x)

theorem above [l.NeBot] [Algebra ℂ V] [IsScalarTower ℂ Base V] (hq : l ≤ around q)
    (h : ConnectedBasis l) :
    ∃ P : Place ℂ V, b.toValues.AtPlace P ∧ P.restrict ℂ Base = point q := by
  have hf : IsFunctionField ℂ V := (IsFunctionField.ratFunc ℂ).finite_extension
  have hs := b.toValues.settled_of_limits (b.limits hq h)
  have hk (c : ℂ) : b.toValues.bounded (algebraMap ℂ V c) :=
    ⟨c,tendsto_const_nhds.congr' (b.constants c).symm⟩
  have ht := b.param_tends hq
  obtain ⟨P,hp⟩ := Values.exists_place hf hs hk ((_root_.map_ne_zero (algebraMap Base V)).mpr (param_ne q)) ht
  exact ⟨P,hp,hp.above ht⟩

end Model

end

/-! ## Extending a bounded branch and dividing a vanishing branch by the coordinate -/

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
