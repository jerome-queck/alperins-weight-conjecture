module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Principal parts in a local coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Surface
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

end AWC.Surface
