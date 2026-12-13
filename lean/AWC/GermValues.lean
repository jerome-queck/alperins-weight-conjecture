module

public import AWC.SpherePoint
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Analytic.Polynomial

/-! # Evaluations up to equality outside a finite set -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

def region (U : Set ℂ) := (cofinite : Filter ℂ) ⊓ 𝓟 U

theorem region_le (U : Set ℂ) : region U ≤ cofinite := inf_le_left
theorem region_mem (U : Set ℂ) : ∀ᶠ z in region U, z ∈ U :=
  mem_inf_of_right (mem_principal_self U)
theorem region_mono {U W : Set ℂ} (h : W ⊆ U) : region W ≤ region U :=
  inf_le_inf_left _ (principal_mono.mpr h)

theorem regular_poly {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in cofinite, p.eval z ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [ne_eq,not_not,Polynomial.IsRoot.def] using Polynomial.finite_setOfPred_isRoot hp

def rv (x : Base) (z : ℂ) := RatFunc.eval (RingHom.id ℂ) z x

theorem regular_denom (x : Base) :
    ∀ᶠ z in cofinite, x.denom.eval₂ (RingHom.id ℂ) z ≠ 0 := regular_poly x.denom_ne_zero

theorem rv_eq (x : Base) (z : ℂ) : rv x z = x.num.eval z / x.denom.eval z := rfl

theorem rv_analytic (x : Base) : ∀ᶠ z in cofinite, AnalyticAt ℂ (rv x) z := by
  filter_upwards [regular_denom x] with z hz
  unfold rv RatFunc.eval
  exact (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) x.num z (Set.mem_univ _)).div
    (AnalyticOnNhd.eval_polynomial x.denom z (Set.mem_univ _)) hz

/-- A field evaluation whose field operations hold eventually for each fixed
pair of elements. This permits poles and exceptional specializations. -/
structure Values (V : Type) [Field V] (l : Filter ℂ) where
  val : V → ℂ → ℂ
  zero : val 0 =ᶠ[l] 0
  one : val 1 =ᶠ[l] 1
  add : ∀ x y, val (x+y) =ᶠ[l] val x + val y
  mul : ∀ x y, val (x*y) =ᶠ[l] val x * val y

variable {V : Type} [Field V] {l m : Filter ℂ}

namespace Values

def germ (b : Values V l) : V →+* Germ l ℂ where
  toFun x := b.val x
  map_zero' := Germ.coe_eq.mpr b.zero
  map_one' := Germ.coe_eq.mpr b.one
  map_add' x y := Germ.coe_eq.mpr (b.add x y)
  map_mul' x y := Germ.coe_eq.mpr (b.mul x y)

def restrict (b : Values V l) (h : m ≤ l) : Values V m where
  val := b.val
  zero := b.zero.filter_mono h
  one := b.one.filter_mono h
  add x y := (b.add x y).filter_mono h
  mul x y := (b.mul x y).filter_mono h

def rational : Values Base cofinite where
  val := rv
  zero := Eventually.of_forall fun z => RatFunc.eval_zero _ _
  one := Eventually.of_forall fun z => RatFunc.eval_one _ _
  add x y := by
    filter_upwards [regular_denom x,regular_denom y] with z hx hy
    exact RatFunc.eval_add _ _ hx hy
  mul x y := by
    filter_upwards [regular_denom x,regular_denom y] with z hx hy
    exact RatFunc.eval_mul _ _ hx hy

end Values
end AWC.Sphere
