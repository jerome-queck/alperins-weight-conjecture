-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import AWC.CocycleLifting
public import TauCeti.Analysis.Fredholm.Schwartz
public import Mathlib.Algebra.Polynomial.Basis

/-! # Constructing a function with a prescribed pole -/

@[expose] public section
noncomputable section
namespace AWC.Surface

/-! ## Principal parts in a local coordinate -/

section
open Function Set TopologicalSpace Metric TauCeti RiemannSurface IsManifold
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
open Filter Bornology
open scoped Classical

def reciprocal (a : X) (z : X) : ℂ := (chartAt ℂ a z - chartAt ℂ a a)⁻¹

def pole (a : X) (p : Polynomial ℂ) (z : X) := (Polynomial.X * p).eval (reciprocal a z)

theorem hol_pole (a : X) (p : Polynomial ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (pole a p) ((chartAt ℂ a).source \ {a}) := by
  have hr : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (reciprocal a) ((chartAt ℂ a).source \ {a}) := by
    have hd := (contMDiffOn_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=1) a)).mdifferentiableOn one_ne_zero
    exact ((hd.mono sdiff_subset).sub (mdifferentiableOn_const (c:=chartAt ℂ a a))).inv
      fun z hz => sub_ne_zero.mpr (fun h => hz.2 ((chartAt ℂ a).injOn hz.1 (mem_chart_source _ _) h))
  exact (Polynomial.differentiable (Polynomial.X * p)).mdifferentiable.comp_mdifferentiableOn hr

theorem mero_pole (a : X) (p : Polynomial ℂ) : RiemannSurface.MeromorphicAt (pole a p) a := by
  have h : RiemannSurface.MeromorphicAt (reciprocal a) a := by
    unfold reciprocal
    simpa only [zpow_neg,zpow_one] using (chartAt ℂ a).meromorphicAt_coordinate_zpow
      (chart_mem_maximalAtlas a) (chartAt ℂ a a) (-1) (mem_chart_source _ _)
  unfold pole
  generalize Polynomial.X * p = q
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (meromorphicAt_const c a).mul (h.pow n)

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem reciprocal_inf (a : X) : Tendsto (reciprocal a) (𝓝[≠] a) (cobounded ℂ) := by
  have ht := tendsto_chartAt_nhdsNE (H:=ℂ) a
  have hf : Tendsto (fun z => chartAt ℂ a z - chartAt ℂ a a) (𝓝[≠] a) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (ht.mono_right nhdsWithin_le_nhds).sub_const (chartAt ℂ a a),?_⟩
    filter_upwards [ht self_mem_nhdsWithin] with z hz
    exact sub_ne_zero.mpr hz
  exact tendsto_inv₀_nhdsNE_zero.comp hf

omit [IsManifold 𝓘(ℂ) 1 X] in
theorem pole_inf (a : X) {p : Polynomial ℂ} (hp : p ≠ 0)
    {f : X → ℂ} (hf : ContinuousAt f a) :
    Tendsto (pole a p + f) (𝓝[≠] a) (cobounded ℂ) := by
  have hd : 0 < (Polynomial.X*p).degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (by rw [Polynomial.natDegree_X_mul hp]; exact Nat.succ_pos _)
  have ht : Tendsto (fun z => ‖pole a p z‖) (𝓝[≠] a) atTop :=
    (Polynomial.X*p).tendsto_norm_atTop hd (tendsto_norm_cobounded_atTop.comp (reciprocal_inf a))
  rw [← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b + (‖f a‖+1))),
    (hf.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (lt_add_one ‖f a‖))] with z hz h
  change b ≤ ‖pole a p z + f z‖
  exact le_trans (by linarith : b ≤ ‖pole a p z‖ - ‖f z‖) (norm_sub_le_norm_add _ _)

end

/-! ## Only finitely many independent obstructions to splitting a holomorphic cocycle -/

section
open Function Set TopologicalSpace Metric TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]
namespace Discs
variable (s : Discs X ι) [Finite ι]

def splits (ξ : s.Z) : Prop :=
  ∃ f : ι → X → ℂ, (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i) (s.B i)) ∧
    ∀ i j, ∀ x ∈ s.B i ⊓ s.B j,
      extend (ξ.val i j) (s.e i x) = f j x - f i x

theorem polynomial_kernel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (m k : E →L[ℂ] F) (hm : Surjective m) (hk : IsCompactOperator k)
    (g : Polynomial ℂ →ₗ[ℂ] F) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ t : E, g p = m t - k t := by
  let S := (m + -k).range
  let _ : Module.Finite ℂ (F ⧸ S) :=
    ContinuousLinearMap.cofg_range_add_of_surjective_of_isCompactOperator m (-k) hm hk.neg
  let f := S.mkQ.comp g
  have hn : ¬ Injective f := by
    intro hi
    let _ := Module.Finite.of_injective f hi
    let _ := (Polynomial.basisMonomials ℂ).linearIndependent.finite
    exact _root_.not_finite ℕ
  obtain ⟨p,hp,hne⟩ := exists_mem_notMem_of_lt
    (bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp hn))
  have hs : g p ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp hp)
  obtain ⟨t,ht⟩ := hs
  exact ⟨p,hne,t,by rw [sub_eq_add_neg]; exact ht.symm⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
theorem polynomial_splits (F : Polynomial ℂ →ₗ[ℂ] s.Z) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ s.splits (F p) := by
  let _ := Fintype.ofFinite ι
  let _ : NormedAddCommGroup s.Data := inferInstance
  let _ : NormedSpace ℂ s.Data := inferInstance
  let m := s.middle.comp s.compatible.subtypeL
  let k := (res s.src s.leW).comp (s.outer.comp s.compatible.subtypeL)
  have hc : IsCompactOperator k :=
    (compact_res s.src s.vw).comp_clm (s.outer.comp s.compatible.subtypeL)
  obtain ⟨p, hp, t, he⟩ := polynomial_kernel (E := s.compatible) (F := s.Z) m k s.onto hc F
  refine ⟨p, hp, ?_⟩
  rw [he]
  refine ⟨fun i => -(extend (t.val.2.2 i) ∘ s.e i), fun i =>
    (chart_read (s.he i) (V := s.B i)
      (fun _ hx => s.src i (s.leW i (s.leV i hx))) _).neg, ?_⟩
  intro i j x hx
  have ht := ((s.compatible_iff _).mp t.property) i j x hx
  change extend (t.val.2.1.val i j - shrink s.e s.leW t.val.1.val i j) (s.e i x) = _
  rw [BoundedHolomorphicFunctions.extend_sub, Pi.sub_apply, shrink_value s.src s.leW _ i j ⟨s.leV i hx.1, s.leV j hx.2⟩]
  simp only [Pi.neg_apply, comp_apply]
  linear_combination -ht

end Discs

end

/-! ## Correcting a nonzero polynomial family by holomorphic functions -/

section
open Function Set TopologicalSpace Metric TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]
namespace Discs
variable (s : Discs X ι) [Finite ι]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem solve (P : Polynomial ℂ →ₗ[ℂ] ι → X → ℂ)
    (h : ∀ p i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (P p i - P p j) (s.U i ∩ s.U j)) :
    ∃ (p : Polynomial ℂ) (_ : p ≠ 0) (g : ι → X → ℂ),
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i) (s.B i)) ∧
      ∀ i j, ∀ x ∈ s.B i ⊓ s.B j, P p i x + g i x = P p j x + g j x := by
  have hZ (p : Polynomial ℂ) : ∃ ξ : s.Z, ∀ i j, ∀ x ∈ s.V i ⊓ s.V j,
      extend (ξ.val i j) (s.e i x) = P p i x - P p j x := by
    exact s.chart_cocycle (W := s.V) (fun i _ hx => s.src i (s.leW i hx))
      (fun i _ hx => s.wu i (subset_closure (s.vw i hx))) (fun i j => P p i - P p j)
      (h p) (by intros; simp)
  choose z hz using hZ
  have he (p : Polynomial ℂ) (i j : ι) (w : ℂ)
      (hw : w ∈ (s.e i).imageOpens (s.V i ⊓ s.V j)) :
      extend ((z p).val i j) w =
        P p i ((s.e i).symm w) - P p j ((s.e i).symm w) := by
    obtain ⟨h1,h2⟩ := (s.e i).mem_imageOpens.mp hw
    simpa only [(s.e i).right_inv h1] using hz p i j _ h2
  let F : Polynomial ℂ →ₗ[ℂ] s.Z := {
    toFun := z
    map_add' := by
      intro p q
      apply Subtype.ext
      funext i j
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro u
      obtain ⟨w, hw⟩ := u
      rw [← extend_apply _ ⟨w, hw⟩, ← extend_apply _ ⟨w, hw⟩]
      change _ = extend ((z p).val i j + (z q).val i j) w
      rw [BoundedHolomorphicFunctions.extend_add,Pi.add_apply,he _ _ _ _ hw,he _ _ _ _ hw,he _ _ _ _ hw]
      simp only [map_add,Pi.add_apply]
      abel
    map_smul' := by
      intro c p
      apply Subtype.ext
      funext i j
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro u
      obtain ⟨w, hw⟩ := u
      rw [← extend_apply _ ⟨w, hw⟩, ← extend_apply _ ⟨w, hw⟩]
      change _ = extend (c • (z p).val i j) w
      rw [BoundedHolomorphicFunctions.extend_smul,Pi.smul_apply,he _ _ _ _ hw,he _ _ _ _ hw]
      simp only [map_smul,Pi.smul_apply,smul_sub] }
  obtain ⟨p,hp,g,hg,hg'⟩ := s.polynomial_splits F
  refine ⟨p,hp,g,hg,fun i j x hx => ?_⟩
  have e := (hz p i j x ⟨s.leV i hx.1,s.leV j hx.2⟩).symm.trans (hg' i j x hx)
  linear_combination e

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [Finite ι] in
theorem patch (f : ι → X → ℂ)
    (h : ∀ i j, ∀ x ∈ s.B i ⊓ s.B j, f i x = f j x) :
    ∃ F : X → ℂ, ∀ i, EqOn F (f i) (s.B i) := by
  choose k hk using s.cov.exists_mem
  exact ⟨fun x => f (k x) x,fun i x hx => h _ _ _ ⟨hk x,hx⟩⟩

end Discs

end

/-! ## Holomorphic corrections away from a prescribed pole -/

open Function Set TopologicalSpace Metric TauCeti RiemannSurface IsManifold
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
open Filter Bornology
open scoped Classical
variable [T2Space X] [CompactSpace X]

theorem disc_refinement (a : X) :
    ∃ (ι : Type) (_ : Finite ι) (s : Discs X ι),
      ∀ i, a ∈ s.U i → s.U i ⊆ (chartAt ℂ a).source := by
  let O : Bool → Opens X := fun b => if b then
    ⟨(chartAt ℂ a).source,(chartAt ℂ a).open_source⟩ else ⟨{a}ᶜ,isOpen_compl_singleton⟩
  have hc : IsOpenCover O := by
    refine .mk (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ?_)
    by_cases hx : x = a
    · subst x;exact ⟨true,mem_chart_source _ _⟩
    exact ⟨false,hx⟩
  obtain ⟨ι,hι,s,h⟩ := nested_discs O hc
  refine ⟨ι,hι,s,?_⟩
  intro i ha
  obtain ⟨b,hb⟩ := h i
  cases b
  · exact ((show a ∉ ({a}ᶜ : Set X) by simp) (hb ha)).elim
  exact hb

namespace Discs
variable (s : Discs X ι) (a : X)

def pp : Polynomial ℂ →ₗ[ℂ] ι → X → ℂ where
  toFun p i := if a ∈ s.U i then pole a p else 0
  map_add' p q := by
    funext i z
    simp only [Pi.add_apply]
    split <;> simp [pole,mul_add]
  map_smul' c p := by
    funext i z
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp [pole]

variable (h : ∀ i, a ∈ s.U i → s.U i ⊆ (chartAt ℂ a).source)
include h
omit [T2Space X] [CompactSpace X] in
theorem hol_pp (p : Polynomial ℂ) (i : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (s.pp a p i) (s.U i \ {a}) := by
  change MDifferentiableOn _ _ (if a ∈ s.U i then pole a p else 0) _
  split
  · rename_i ha
    exact (hol_pole a p).mono (sdiff_subset_sdiff_left (h i ha))
  exact mdifferentiableOn_const

omit [T2Space X] [CompactSpace X] in
theorem hol_diff (p : Polynomial ℂ) (i j : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (s.pp a p i - s.pp a p j) (s.U i ∩ s.U j) := by
  by_cases ha : a ∈ s.U i ∩ s.U j
  · have he : s.pp a p i = s.pp a p j := by simp [pp,ha.1,ha.2]
    rw [he,sub_self]
    exact mdifferentiableOn_const
  have hn {x : X} (hx : x ∈ s.U i ∩ s.U j) : x ∉ ({a} : Set X) := by
    rintro rfl;exact ha hx
  exact ((s.hol_pp a h p i).mono fun z (hx : z ∈ s.U i ∩ s.U j) => ⟨hx.1,hn hx⟩).sub
    ((s.hol_pp a h p j).mono fun z (hx : z ∈ s.U i ∩ s.U j) => ⟨hx.2,hn hx⟩)

omit h [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem bU (i : ι) : (s.B i : Set X) ⊆ s.U i :=
  fun _ hx => s.wu i (subset_closure (s.leW i (s.leV i hx)))

variable [Finite ι]

theorem corrected :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F {a}ᶜ ∧
      RiemannSurface.MeromorphicAt F a ∧ Tendsto F (𝓝[≠] a) (cobounded ℂ) := by
  obtain ⟨p,hp,g,hg,hg'⟩ := s.solve (s.pp a) (s.hol_diff a h)
  obtain ⟨F,hF⟩ := s.patch (fun i => s.pp a p i + g i) hg'
  obtain ⟨i,hi⟩ := s.cov.exists_mem a
  have hloc : pole a p + g i =ᶠ[𝓝[≠] a] F := by
    have hP : s.pp a p i = pole a p := by simp [pp,s.bU _ hi]
    filter_upwards [nhdsWithin_le_nhds ((s.B i).isOpen.mem_nhds hi)] with z hz
    rw [hF i hz,hP]
  have hc : ∀ᶠ z in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g i) z := by
    filter_upwards [(s.B i).isOpen.mem_nhds hi] with _ hz
    exact (hg i).mdifferentiableAt ((s.B i).isOpen.mem_nhds hz)
  refine ⟨F,?_,((mero_pole a p).add (meromorphicAt_of_eventually_mdifferentiableAt hc)).congr hloc,
    (pole_inf a hp hc.self_of_nhds.continuousAt).congr' hloc⟩
  intro x hx
  obtain ⟨j,hj⟩ := s.cov.exists_mem x
  have ho := (s.B j).isOpen.inter (isOpen_compl_singleton (x:=a))
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F ((s.B j : Set X) ∩ {a}ᶜ) := by
    refine MDifferentiableOn.congr (f:=s.pp a p j + g j) ?_ (fun z hz => hF j hz.1)
    exact ((s.hol_pp a h p j).mono fun z (hz : z ∈ (s.B j : Set X) ∩ {a}ᶜ) => ⟨s.bU j hz.1,hz.2⟩).add
      ((hg j).mono inter_subset_left)
  exact (hd.mdifferentiableAt (ho.mem_nhds ⟨hj,hx⟩)).mdifferentiableWithinAt

end Discs

end AWC.Surface
