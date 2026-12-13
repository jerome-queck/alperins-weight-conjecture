module

public import AWC.BoundedLift

/-! # Separating distinct prolongations of a surjective valuation -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function
variable {K Γ E I : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : I → Valuation E Γ}


variable [Fintype I] (hw : Over v w) (ho : Surjective v) (hd : Injective w)
include hw ho hd

theorem separate_pair {i j : I} (h : i ≠ j) :
    ∃ y : E, Bounded w y ∧ w i y = 1 ∧ w j y < 1 := by
  have hn : ∃ x, w i x ≠ w j x := by
    by_contra! hx
    exact h (hd (Valuation.ext hx))
  obtain ⟨x,hx⟩ := hn
  have ht : w i x ≠ 0 := fun he => hx (by rw [(w i).zero_iff.mp he,map_zero,map_zero])
  obtain ⟨c,hc⟩ := ho ((w i x)⁻¹)
  have hi : w i (c • x) = 1 := by rw [hw.smul,hc,inv_mul_cancel₀ ht]
  have hj : w j (c • x) ≠ 1 := by
    rw [hw.smul,hc]
    intro he
    exact hx (mul_left_cancel₀ (inv_ne_zero ht) ((inv_mul_cancel₀ ht).trans he.symm))
  obtain ⟨y,hy,hz,hsmall⟩ := bounded_lift hw ho (c • x)
  refine ⟨y,hy,?_,hsmall j hj⟩
  have he := (w i).map_add_eq_of_lt_left (x := c • x) (y := -(c • x-y)) (by
    rw [Valuation.map_neg]; exact (hz i hi.le).trans_eq hi.symm)
  rwa [← sub_eq_add_neg,sub_sub_cancel,hi] at he

theorem separate (i : I) (s : Finset I) :
    ∃ y : E, Bounded w y ∧ w i y = 1 ∧ ∀ j ∈ s, i ≠ j → w j y < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ => (map_one _).le,map_one _,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨y,hy,hi,hys⟩ := ih
    by_cases he : i = j
    · refine ⟨y,hy,hi,?_⟩
      intro t ht hn
      exact hys t ((Finset.mem_insert.mp ht).resolve_left (fun h => hn (he.trans h.symm))) hn
    obtain ⟨z,hz,hzi,hzj⟩ := separate_pair hw ho hd he
    refine ⟨y*z,fun t => ?_,by rw [map_mul,hi,hzi,one_mul],?_⟩
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hz t)).trans (hy t)
    · intro t ht hn
      rw [map_mul]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (mul_le_of_le_one_left zero_le (hy _)).trans_lt hzj
      · exact (mul_le_of_le_one_right zero_le (hz _)).trans_lt (hys _ ht hn)

end AWC.Valued
