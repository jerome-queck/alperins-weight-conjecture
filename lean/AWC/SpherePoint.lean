module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import Mathlib.Analysis.Complex.Polynomial.Basic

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

end AWC.Sphere
