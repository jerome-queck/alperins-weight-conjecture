module

public import AWC.SeparateValuations

/-! # Lifting tuples of residues independently -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function
variable {K Γ E I : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : I → Valuation E Γ}

variable {k L : Type*} [Field k] [Field L] [Algebra k L]


variable [Fintype I] (hw : Over v w) (ho : Surjective v) (hd : Injective w)
    (r : ∀ i, Reduction (w i) L)
include hw ho hd

theorem lift_at (i : I) (a : L) :
    ∃ z : E, Bounded w z ∧ (r i).red z = a ∧ ∀ j, i ≠ j → (r j).red z = 0 := by
  obtain ⟨b,hb,hi,hj⟩ := separate hw ho hd i Finset.univ
  have hn : (r i).red b ≠ 0 := fun h =>
    (lt_irrefl _ ((hi.symm.trans_lt (((r i).zero (hb _)).mp h))))
  obtain ⟨x,hx,hax⟩ := (r i).onto (a / (r i).red b)
  obtain ⟨y,hy,hc,_⟩ := bounded_lift hw ho x
  have he := ((r i).eq hx (hy _)).mpr (hc i hx)
  refine ⟨y*b,fun j => ?_,?_,?_⟩
  · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hb _)).trans (hy _)
  · rw [(r i).mul (hy _) (hb _),← he,hax,div_mul_cancel₀ _ hn]
  · intro j h
    rw [(r j).mul (hy _) (hb _),((r j).zero (hb _)).mpr (hj _ (Finset.mem_univ _) h),mul_zero]

theorem simultaneous (a : I → L) : ∃ z : E, Bounded w z ∧ ∀ i, (r i).red z = a i := by
  classical
  choose x hx hs ht using fun i => lift_at hw ho hd r i (a i)
  refine ⟨∑ i, x i,fun j => (w j).map_sum_le fun i _ => hx i j,fun j => ?_⟩
  rw [(r j).sum (fun i _ => hx i j),Finset.sum_eq_single j]
  · exact hs _
  · exact fun i _ h => ht _ _ h
  · simp

end AWC.Valued
