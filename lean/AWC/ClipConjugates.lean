module

public import AWC.SmallRoots
public import AWC.ExtendValuation

/-! # Simultaneous separation without a surjectivity assumption on values -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

variable [Algebra.IsAlgebraic K L]

theorem finite_conjugates (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    (Set.range fun g : Gal(L/K) => g x).Finite := by
  apply ((minpoly K x).rootSet_finite L).subset
  rintro _ ⟨g,rfl⟩
  exact mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
    by rw [aeval_algHom_apply,minpoly.aeval,map_zero]⟩

variable (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a))
include ht

theorem clip_conjugates {x : L} (hx : t x = 1) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧ (w (g x) ≠ 1 → w (g y) < 1) := by
  classical
  let s := (finite_conjugates K x).toFinset.filter (fun z => 1 < w z)
  have he (g : Gal(L/K)) (hg : 1 < w (g x)) : g x ∈ s :=
    Finset.mem_filter.mpr ⟨(finite_conjugates K x).mem_toFinset.mpr ⟨g,rfl⟩,hg⟩
  by_cases h : s.Nonempty
  · obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s w h
    have hz' := (Finset.mem_filter.mp hz).2
    obtain ⟨n,c,hn,_,hc⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) z)
    let b := algebraMap K L c
    have hp := one_lt_pow₀ hz' hn.ne'
    have hb : w b⁻¹ < 1 := by rw [map_inv₀,← hc]; exact inv_lt_one_of_one_lt₀ hp
    have ht' : t b⁻¹ < 1 := by rwa [map_inv₀,← ht,← map_inv₀]
    refine ⟨x^n / (1+b⁻¹*(x^n)^3),?_,fun g => ?_⟩
    · have hh : t (x^n) = 1 := by rw [map_pow,hx,one_pow]
      exact (clip_small t ht' hh.le).1.trans hh
    rw [map_div₀,map_pow,map_add,map_one,map_mul,map_inv₀,g.commutes,map_pow,map_pow]
    rcases le_or_gt (w (g x)) 1 with h₁ | h₁
    · have hh : w (g x ^ n) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le h₁
      rw [(clip_small w hb hh).1]
      exact ⟨hh,fun hne => by rw [map_pow];exact pow_lt_one₀ zero_le (lt_of_le_of_ne h₁ hne) hn.ne'⟩
    have hh : 1 < w (g x ^ n) := by rw [map_pow];exact one_lt_pow₀ h₁ hn.ne'
    have hh' : 1 ≤ w b⁻¹ * w (g x ^ n) := by
      rw [map_inv₀,← hc,map_pow,le_inv_mul_iff₀ (zero_lt_one.trans hp),mul_one]
      exact pow_le_pow_left₀ zero_le (hmin _ (he g h₁)) _
    exact ⟨(clip_large w hh hh').le,fun _ => clip_large w hh hh'⟩
  refine ⟨x,hx,fun g => ?_⟩
  have hh := le_of_not_gt fun e => h ⟨_,he g e⟩
  exact ⟨hh,lt_of_le_of_ne hh⟩

end AWC.Valued
