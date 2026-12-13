module

public import AWC.UnitVector

/-! # Removing one coordinate while preserving the splitting property -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

structure Pivot (v : Valuation K Γ) (w : I → Valuation E Γ)
    (W : Submodule K V) where
  over : Over v w
  i : I
  x : V
  mem : x ∈ W
  iso : Isolated w i x.val
  f : V →ₗ[K] K
  one : f x = 1
  le : ∀ y, v (f y) ≤ w i y.val

namespace Pivot
variable {W : Submodule K V} (b : Pivot v w W)

def nextSpace : Submodule K V := W ⊓ LinearMap.ker b.f
def cut (y : V) : V := y - b.f y • b.x

theorem smaller : b.nextSpace < W := by
  refine lt_of_le_not_ge inf_le_left fun h => ?_
  have hz := LinearMap.mem_ker.mp (h b.mem).2
  exact one_ne_zero (b.one.symm.trans hz)

theorem cut_mem {y : V} (hy : y ∈ W) : b.cut y ∈ b.nextSpace :=
  ⟨W.sub_mem hy (W.smul_mem _ b.mem), LinearMap.mem_ker.mpr (by simp [cut,b.one])⟩

theorem cut_close {y : V} (h : v (b.f y) < 1) (j : I) :
    w j (y.val - (b.cut y).val) < 1 := by
  change w j (y.val - (y.val - b.f y • b.x.val)) < 1
  rw [sub_sub_cancel,b.over.smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b.iso.bounded j) zero_le) (by rwa [mul_one])

theorem cut_bound {y : V} (hy : Bounded w y.val) : Bounded w (b.cut y).val := by
  intro j
  apply (w j).map_sub_le (hy _)
  rw [coe_smul,b.over.smul]
  exact (mul_le_mul_of_nonneg_left (b.iso.bounded j) zero_le).trans
    (by rw [mul_one]; exact (b.le _).trans (hy _))

theorem cut_else {y : V} (hy : Bounded w y.val) {j : I} (hj : j ≠ b.i) :
    w j (y.val - (b.cut y).val) < 1 := by
  change w j (y.val - (y.val - b.f y • b.x.val)) < 1
  rw [sub_sub_cancel,b.over.smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((b.le y).trans (hy _)) zero_le)
    (by rw [one_mul]; exact b.iso.2 j hj)

theorem split (h : RestrictedSplit w W) : RestrictedSplit w b.nextSpace := by
  intro j y hy hb
  obtain ⟨z,hz,hc,hs⟩ := h j y hy.1 hb
  have hl : v (b.f z) < 1 := by
    by_cases he : b.i = j
    · subst j
      have hf := (b.le (y-z)).trans_lt hc
      rwa [map_sub, LinearMap.mem_ker.mp hy.2, zero_sub, Valuation.map_neg] at hf
    exact (b.le z).trans_lt (hs _ he)
  refine ⟨b.cut z,b.cut_mem hz,?_,fun l hn => ?_⟩
  · simpa only [sub_add_sub_cancel] using (w j).map_add_lt hc (b.cut_close hl j)
  · simpa only [sub_sub_cancel] using (w l).map_sub_lt (hs l hn) (b.cut_close hl l)

theorem transfer {j : I} {y : V} (hy : Bounded w y.val) (he : w j y.val = 1)
    (hn : ¬ (b.i = j ∧ v (b.f y) = 1)) :
    w j (y.val - (b.cut y).val) < 1 ∧ w j (b.cut y).val = 1 := by
  suffices hc : w j (y.val - (b.cut y).val) < 1 from ⟨hc,equal_of_close he hc⟩
  by_cases hij : j = b.i
  · exact b.cut_close (lt_of_le_of_ne ((b.le _).trans (hy _)) fun e => hn ⟨hij.symm,e⟩) _
  exact b.cut_else hy hij

end Pivot
end AWC.Valued
