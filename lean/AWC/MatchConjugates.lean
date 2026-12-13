module

public import AWC.ClipConjugates

/-! # Matching any finite set of values by a single conjugation -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

variable [Normal K L] (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a))
include ht

theorem test_value (x : L) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧ (w (g x) ≠ t x → w (g y) < 1) := by
  by_cases h : x = 0
  · exact ⟨1,by simp,by simp [h]⟩
  obtain ⟨n,c,hn,_,hc⟩ := t.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  let b := algebraMap K L c
  have hb : t b ≠ 0 := hc ▸ pow_ne_zero n (t.ne_zero_iff.mpr h)
  have hx : t (x^n / b) = 1 := by rw [map_div₀,map_pow,hc,div_self hb]
  obtain ⟨y,hy,ha⟩ := clip_conjugates ht hx
  refine ⟨y,hy,fun g => ⟨(ha g).1,fun he => (ha g).2 ?_⟩⟩
  rw [map_div₀,map_pow,g.commutes,map_div₀,map_pow,ht]
  intro e
  exact he ((pow_left_inj₀ zero_le zero_le hn.ne').mp ((div_eq_one_iff_eq hb).mp e |>.trans hc.symm))

theorem test_values (s : Finset L) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧
      ∀ x ∈ s, w (g x) ≠ t x → w (g y) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y,hy,ha⟩ := ih
    obtain ⟨z,hz,hb⟩ := test_value ht a
    refine ⟨y*z,by rw [map_mul,hy,hz,mul_one],fun g => ?_⟩
    rw [map_mul,map_mul]
    have h₁ := mul_le_of_le_one_left (zero_le (a := w (g z))) (ha g).1
    have h₂ := mul_le_of_le_one_right (zero_le (a := w (g y))) (hb g).1
    refine ⟨h₂.trans (ha g).1,fun x hx he => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact h₁.trans_lt ((hb g).2 he)
    exact h₂.trans_lt ((ha g).2 x h he)

theorem match_conjugates (s : Finset L) :
    ∃ g : Gal(L/K), ∀ x ∈ s, w (g x) = t x := by
  obtain ⟨y,hy,hg⟩ := test_values ht s
  obtain ⟨g,he⟩ := not_forall.mp (orbit_unit_normal ht hy)
  exact ⟨g,fun x hx => by_contra fun h => he ((hg g).2 _ hx h)⟩

end AWC.Valued
