-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Extension

/-! # Prolonging a valuation with a divisible value group -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Valuation HasExtension
variable {B Y Γ : Type*} [Field B] [Field Y] [Algebra B Y]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ}

theorem extend_ring (u : Valuation B Γ) (Y : Type*) [Field Y] [Algebra B Y] :
    ∃ A : ValuationSubring Y, u.HasExtension A.valuation := by
  let f := (algebraMap B Y).comp u.valuationSubring.subtype
  obtain ⟨A,hA,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A,ofComapInteger ?_⟩
  ext b
  change A.valuation (algebraMap B Y b) ≤ 1 ↔ u b ≤ 1
  refine ⟨fun hb => ?_, fun hb => (A.valuation_le_one_iff _).mpr (hA ⟨b,hb⟩)⟩
  by_contra! h
  have hx : u b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  let x : u.valuationSubring := ⟨b⁻¹,hx.le⟩
  let g : u.valuationSubring →+* A := f.codRestrict A.toSubring hA
  have hy : x ∈ IsLocalRing.maximalIdeal _ := (Valuation.mem_maximalIdeal_iff B u).mpr hx
  have hz : g x ∈ IsLocalRing.maximalIdeal _ := fun e => hy ((isUnit_map_iff g x).mp e)
  have ht : A.valuation (algebraMap B Y b⁻¹) < 1 := (A.valuation_lt_one_iff _).mp hz
  rw [map_inv₀,map_inv₀] at ht
  have hn : A.valuation (algebraMap B Y b) ≠ 0 := fun e => h.not_ge (by
    rw [((algebraMap B Y).injective ((A.valuation.zero_iff.mp e).trans (map_zero _).symm)),map_zero]
    exact zero_le)
  exact ht.not_ge (one_le_inv₀ (pos_of_ne_zero hn) |>.mpr hb)

def RootClosed (u : Valuation B Γ) : Prop :=
  ∀ b : B, ∀ n : ℕ, 0 < n → ∃ c : B, u c ^ n = u b

variable {Δ : Type*} [LinearOrderedCommGroupWithZero Δ]
    (w : Valuation Y Δ) [u.HasExtension w] [Algebra.IsAlgebraic B Y]

theorem value_in_base (h : RootClosed u) (y : Y) : ∃ b : B, w y = w (algebraMap B Y b) := by
  obtain ⟨n,r,hn,_,he⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := B) y)
  obtain ⟨b,hb⟩ := h r n hn
  refine ⟨b,(pow_left_inj₀ zero_le zero_le hn.ne').mp ?_⟩
  rw [he,← map_pow,← map_pow,val_map_eq_iff u w,map_pow,hb]

include w in
theorem extend_same (h : RootClosed u) : ∃ t : Valuation Y Γ, ∀ b, t (algebraMap B Y b) = u b := by
  choose f hf using value_in_base w h
  have hr (b : B) : u (f (algebraMap B Y b)) = u b := (val_map_eq_iff u w _ _).mp (hf _).symm
  let g : Y →*₀ Γ :=
    { toFun := fun y => u (f y)
      map_one' := by simpa using hr 1
      map_zero' := by simpa using hr 0
      map_mul' := by
        intro a b
        rw [← map_mul,← val_map_eq_iff u w,map_mul,map_mul,← hf,← hf,← hf,map_mul] }
  have hle (x y : Y) : g x ≤ g y ↔ w x ≤ w y := by
    change u (f x) ≤ u (f y) ↔ _
    rw [← val_map_le_iff u w,← hf,← hf]
  refine ⟨⟨g,fun a b => ?_⟩,hr⟩
  exact le_max_iff.mpr ((le_max_iff.mp (w.map_add a b)).imp (hle _ _).mpr (hle _ _).mpr)

theorem extend (u : Valuation B Γ) (h : RootClosed u)
    (Y : Type*) [Field Y] [Algebra B Y] [Algebra.IsAlgebraic B Y] :
    ∃ t : Valuation Y Γ, ∀ b, t (algebraMap B Y b) = u b := by
  obtain ⟨A,ha⟩ := extend_ring u Y
  exact extend_same A.valuation h

end AWC.Valued
