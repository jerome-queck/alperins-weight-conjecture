-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.UnitTimes

/-! # Strict contractions of the maximal ideal and simple quadratic roots -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

namespace Reduction
variable (r : Reduction v S)

theorem contract (hs : Spherical v) (T : K → K) (hb : ∀ x, v x < 1 → v (T x) < 1)
    (hc : ∀ x y, v x < 1 → v y < 1 → x ≠ y → v (T x - T y) < v (x-y)) :
    ∃ t, v t < 1 ∧ T t = t := by
  let s := Set.range (fun x : {x // v x < 1} => (x.val,v (T x.val - x.val)))
  obtain ⟨t,ht⟩ := hs s (by
    rintro _ ⟨⟨x,hx⟩,rfl⟩ _ ⟨⟨y,hy⟩,rfl⟩
    change v (x-y) ≤ max (v (T x - x)) (v (T y - y))
    by_contra! h
    have hn : x ≠ y := sub_ne_zero.mp (v.ne_zero_iff.mp (zero_le.trans_lt h).ne')
    have he := (v.map_sub (T x - x) (T y - y)).trans_lt h
    rw [sub_sub_sub_comm] at he
    exact (hc x y hx hy hn).ne (v.map_eq_of_sub_lt he))
  have hh (x : K) (hx : v x < 1) : v (t-x) ≤ v (T x - x) := ht _ ⟨⟨x,hx⟩,rfl⟩
  have hu : v t < 1 := by
    have hm := hh 0 (by simp)
    rw [sub_zero,sub_zero] at hm
    exact hm.trans_lt (hb 0 (by simp))
  refine ⟨t,hu,?_⟩
  by_contra he
  have h := hh (T t) (hb _ hu)
  rw [v.map_sub_swap] at h
  exact (hc _ _ (hb _ hu) hu he).not_ge h

theorem solve_quadratic (hs : Spherical v) {a b c : K}
    (ha : v a ≤ 1) (hb : v b = 1) (hc : v c < 1) :
    ∃ t, v t < 1 ∧ a*t^2 + b*t + c = 0 := by
  let T := fun x => -(a*x^2+c)/b
  have hn : b ≠ 0 := v.ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have h₁ (x : K) (hx : v x < 1) : v (T x) < 1 := by
    rw [show T x = _ from rfl,map_div₀,Valuation.map_neg,hb,div_one]
    apply (v.map_add _ _).trans_lt
    rw [map_mul,map_pow,sq]
    exact max_lt ((mul_le_of_le_one_left zero_le ha).trans_lt
      ((mul_le_of_le_one_right zero_le hx.le).trans_lt hx)) hc
  have h₂ (x y : K) (hx : v x < 1) (hy : v y < 1) (he : x ≠ y) :
      v (T x-T y) < v (x-y) := by
    rw [show T x-T y = -(a*(x+y)*(x-y))/b from by unfold T;ring,
      map_div₀,Valuation.map_neg,hb,div_one,map_mul,map_mul]
    exact mul_lt_of_lt_one_left (pos_of_ne_zero (v.ne_zero_iff.mpr (sub_ne_zero.mpr he)))
      ((mul_le_of_le_one_left zero_le ha).trans_lt ((v.map_add _ _).trans_lt (max_lt hx hy)))
  obtain ⟨t,ht,e⟩ := contract hs T h₁ h₂
  refine ⟨t,ht,?_⟩
  have hd : -(a*t^2+c) = t*b := (div_eq_iff hn).mp e
  linear_combination -hd

end Reduction
end AWC.Valued
