-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Analytic.Polynomial

/-! # The places of the complex rational function field -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

abbrev Base := RatFunc ℂ

def point : Option ℂ ≃ Place ℂ Base where
  toFun q := (Place.ratFuncDegreeOneEquiv ℂ q).val
  invFun P := (Place.ratFuncDegreeOneEquiv ℂ).symm ⟨P,
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc ℂ)⟩
  left_inv q := (Place.ratFuncDegreeOneEquiv ℂ).symm_apply_apply q
  right_inv _ := congrArg Subtype.val ((Place.ratFuncDegreeOneEquiv ℂ).apply_symm_apply _)

theorem point_none : point none = Place.infty ℂ := Place.ratFuncDegreeOneEquiv_none ℂ
theorem point_some (c : ℂ) : point (some c) = Place.adicOfIrreducible (irreducible_X_sub_C c) :=
  Place.ratFuncDegreeOneEquiv_some ℂ c

def param : Option ℂ → Base
  | none => RatFunc.X⁻¹
  | some c => RatFunc.X - algebraMap ℂ Base c

theorem param_ord (q : Option ℂ) : (point q).ord (param q) = 1 := by
  cases q with
  | none => rw [point_none]; exact Place.ord_infty_inv_X
  | some c =>
    apply (point (some c)).isUniformizer_iff_ord_eq_one.mp
    have h := Place.isUniformizer_adicOfIrreducible (irreducible_X_sub_C c)
    rw [map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C] at h
    rw [point_some]
    exact h

theorem param_ne (q : Option ℂ) : param q ≠ 0 := by
  intro h
  have hq := param_ord q
  rw [h,Place.ord_zero] at hq
  exact zero_ne_one hq

theorem param_lt (q : Option ℂ) : (point q).valuation (param q) < 1 :=
  ((point q).valuation_lt_one_iff_ord_pos (param_ne q)).mpr (by rw [param_ord];decide)

theorem point_iff {q : Option ℂ} {P : Place ℂ Base} :
    P = point q ↔ P.valuation (param q) < 1 := by
  constructor
  · rintro rfl; exact param_lt q
  cases q with
  | none =>
    rw [point_none,param,map_inv₀,inv_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm
      (mt (map_eq_zero P.valuation).mp RatFunc.X_ne_zero))),Place.one_lt_valuation_X_iff_eq_infty]
    exact id
  | some c =>
    intro h
    have hn : P ≠ Place.infty ℂ := by
      rw [ne_eq,← Place.one_lt_valuation_X_iff_eq_infty,not_lt]
      have hv := P.mem_integers_iff.mp (P.algebraMap_mem_integers c)
      have ht := (P.valuation.map_add (RatFunc.X - algebraMap ℂ Base c) (algebraMap ℂ Base c)).trans
        (max_le h.le hv)
      rwa [sub_add_cancel] at ht
    obtain ⟨p,rfl⟩ := point.surjective P
    cases p with
    | none => exact (hn point_none).elim
    | some b =>
      have he : b = c := (point (some b)).eq_of_valuation_sub_lt_one (param_lt (some b)) h
      rw [he]

/-! ## Evaluations up to equality outside a finite set -/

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
