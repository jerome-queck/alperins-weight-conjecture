-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.UnitVector
public import AWC.UniquePlace

/-! # Removing one coordinate while preserving the splitting property -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

section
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

end

/-!
## A connectedness theorem for reduced section spaces

No compactness or discrete-value hypothesis is used here.
-/

variable [Fintype I] [Nonempty I] [FiniteDimensional K V]

theorem sliced (hw : Over v w) (ho : Surjective v) (hs : Spherical v) (n : ℕ)
    (W : Submodule K V) (hd : finrank K W ≤ n) (h : RestrictedSplit w W) :
    ∃ (label : Fin n → I) (f : Fin n → V →ₗ[K] K),
      (∀ a x, v (f a x) ≤ w (label a) x.val) ∧
      ∀ i (x : V), x ∈ W → Bounded w x.val → w i x.val = 1 →
        ∃ a, label a = i ∧ v (f a x) = 1 := by
  induction n generalizing W
  all_goals
    by_cases hn : W = ⊥
    · subst W
      refine ⟨fun _ => Classical.arbitrary _, fun _ => 0,
        fun a x => by simp, fun i x hx _ he => ?_⟩
      simp [show x = 0 from hx] at he
  · exact False.elim ((not_lt_of_ge hd) (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)))
  · rename_i n ih
    obtain ⟨i,x,hx,hi⟩ := h.pivot hw ho hn
    obtain ⟨f,hf,hl⟩ := (hw.gauge i V).detect hs x hi.1
    let b : Pivot v w W := ⟨hw,i,x,hx,hi,f,hf,hl⟩
    have hd' := Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt b.smaller).trans_le hd)
    obtain ⟨l,g,hg,hg'⟩ := ih b.nextSpace hd' (b.split h)
    refine ⟨Fin.cons b.i l, Fin.cons b.f g, ?_, ?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact b.le
      | succ a => exact hg a
    · intro j y hy hb he
      by_cases he' : b.i = j ∧ v (b.f y) = 1
      · exact ⟨0,he'⟩
      obtain ⟨hc,hu⟩ := b.transfer hb he he'
      obtain ⟨a,ha,ha'⟩ := hg' j (b.cut y) (b.cut_mem hy) (b.cut_bound hb) hu
      refine ⟨a.succ,ha,?_⟩
      change v (g a y) = 1
      apply equal_of_close ha'
      rw [Valuation.map_sub_swap, ← map_sub]
      exact (hg a _).trans_lt (by rw [ha]; exact hc)

theorem coordinates_of_split (hw : Over v w) (ho : Surjective v) (hs : Spherical v)
    (h : Splits w V) :
    ∃ label : Fin (finrank K V) → I, Nonempty (Coordinates v w V label) := by
  have ht : RestrictedSplit w (⊤ : Submodule K V) := by
    intro i x _ hx
    obtain ⟨y,hy⟩ := h i x hx
    exact ⟨y,mem_top,hy⟩
  obtain ⟨l,f,hf,hd⟩ := sliced hw ho hs (finrank K V) ⊤ (Submodule.finrank_le _) ht
  exact ⟨l,⟨hw,ho,LinearMap.pi f,hf,fun i x => hd i x mem_top⟩⟩

theorem unique_place (hw : Over v w) (ho : Surjective v) (hs : Spherical v)
    (hn : V ≠ ⊥) (h : Splits w V) (ht : ProductTest w V) : Subsingleton I := by
  obtain ⟨label,⟨C⟩⟩ := coordinates_of_split hw ho hs h
  let _ : Nonempty (Fin (finrank K V)) := ⟨⟨0,Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)⟩⟩
  exact C.unique (Fintype.card_fin _).symm ht

end AWC.Valued
