module

public import AWC.AnalyticModel

/-! # An algebraic branch has a limit on a connected side of a puncture -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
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
end AWC.Sphere
