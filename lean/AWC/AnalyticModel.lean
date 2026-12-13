module

public import AWC.ConnectedLimits

/-! # Analytic branches of an extension of the rational function field -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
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

def translate (σ : Gal(V/Base)) : Model V l where
  val x := b.val (σ x)
  zero := by rw [map_zero];exact b.zero
  one := by rw [map_one];exact b.one
  add x y := by rw [map_add];exact b.add _ _
  mul x y := by rw [map_mul];exact b.mul _ _
  scalar x := by rw [σ.commutes];exact b.scalar _
  analytic x := b.analytic _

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
end AWC.Sphere
