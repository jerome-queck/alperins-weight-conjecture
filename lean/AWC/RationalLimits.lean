module

public import AWC.Around

/-! # The algebraic places on the sphere are the analytic limit rings -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Bornology (cobounded)

def HasLimit (f : ℂ → ℂ) (l : Filter ℂ) :=
  (∃ c, Tendsto f l (𝓝 c)) ∨ Tendsto f l (cobounded ℂ)

theorem meromorphic_limit {f : ℂ → ℂ} {q : Option ℂ} (hf : MeromorphicAt (f ∘ unc q) 0) :
    HasLimit f (around q) := by
  unfold HasLimit
  simp_rw [tendsto_around_iff]
  rcases le_or_gt 0 (meromorphicOrderAt (f ∘ unc q) 0) with hn|hn
  · exact Or.inl (tendsto_nhds_of_meromorphicOrderAt_nonneg hf hn)
  exact Or.inr (tendsto_cobounded_of_meromorphicOrderAt_neg hn)

theorem Values.settled_of_limits {V : Type} [Field V] {l : Filter ℂ} (b : Values V l)
    (h : ∀ x, HasLimit (b.val x) l) : b.settled := by
  intro x
  rcases h x with hx|hx
  · exact Or.inl hx
  exact Or.inr ⟨0,(tendsto_inv₀_cobounded.comp hx).congr' (b.inv x).symm⟩

theorem unc_mero (q : Option ℂ) : MeromorphicAt (unc q) 0 := by
  have hi : MeromorphicAt (id : ℂ → ℂ) 0 := analyticAt_id.meromorphicAt
  cases q with
  | none => exact hi.inv
  | some c => exact hi.add (.const c 0)

theorem mero_eval (q : Option ℂ) (p : ℂ[X]) :
    MeromorphicAt (fun z => p.eval (unc q z)) 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.add hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (MeromorphicAt.const c 0).mul ((unc_mero q).pow n)

theorem rv_limit (q : Option ℂ) (x : Base) : HasLimit (rv x) (around q) :=
  meromorphic_limit ((mero_eval q x.num).div (mero_eval q x.denom))

theorem rv_const (c : ℂ) : rv (algebraMap ℂ Base c) = fun _ => c := by
  funext z
  rw [rv,show algebraMap ℂ Base = RatFunc.C from RatFunc.algebraMap_eq_C,RatFunc.eval_C]
  rfl

theorem base_limit (q : Option ℂ) :
    (Values.rational.restrict (around_le q)).AtPlace (point q) := by
  let b := Values.rational.restrict (around_le q)
  have hs := b.settled_of_limits (rv_limit q)
  have hc (c : ℂ) : b.bounded (algebraMap ℂ Base c) :=
    ⟨c,by change Tendsto (rv _) _ _;rw [rv_const];exact tendsto_const_nhds⟩
  obtain ⟨P,hp⟩ := Values.exists_place (IsFunctionField.ratFunc ℂ) hs hc (param_ne q) (param_limit q)
  have he : P = point q := point_iff.mpr (hp.zero.mpr (param_limit q))
  exact he ▸ hp

theorem rv_bounded {q : Option ℂ} {x : Base} (hx : (point q).valuation x ≤ 1) :
    ∃ c : ℂ, Tendsto (rv x) (around q) (𝓝 c) :=
  (base_limit q x).mp hx

end AWC.Sphere
