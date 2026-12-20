-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Poset

/-! # Restricting upper sums to a normalizer -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Poset
open scoped Classical
universe u

section
variable {α R : Type*} [PartialOrder α] [Fintype α] [AddCommGroup R]

def collect (c : α → α) (d : α → R) (y : α) : R :=
  ∑ x, if c x = y then d x else 0

theorem collect_upper (c : α → α) (d : α → R) (y : α) :
    upper (collect c d) y = ∑ x, if y ≤ c x then d x else 0 := by
  unfold upper collect
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← ite_and]
  rw [Finset.sum_eq_single_of_mem (c x) (Finset.mem_univ _)]
  · simp
  · exact fun u _ hu => ite_eq_right (fun h => hu h.2.symm)

end

/-! ## Restricting an upper sum and cancelling a normal subgroup -/

variable {α R : Type*} [AddCommGroup R]

section
variable [SemilatticeInf α] [Fintype α]

theorem difference_restrict (s : α → Prop) (f : α → R) (x n : α) (hx : x ≤ n)
    (hs : ∀ y, x ≤ y → s y → s (y ⊓ n))
    (hlt : ∀ y, x < y → s y → x < y ⊓ n) :
    difference s f x = difference (fun y => s y ∧ y ≤ n) f x := by
  let c (y : α) := y ⊓ n
  let d := difference s f
  have h : ∀ y, x ≤ y → (s y ∧ y ≤ n) → upper (collect c d) y = f y := by
    intro y _ hy
    rw [collect_upper,← upper_difference f hy.1,upper]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [show y ≤ c z ↔ y ≤ z from le_inf_iff.trans (and_iff_left hy.2)]
  have hz : ∀ y, x ≤ y → ¬ (s y ∧ y ≤ n) → collect c d y = 0 := by
    intro y hy hbad
    apply Finset.sum_eq_zero
    intro z _
    split
    · next hz =>
      subst y
      exact difference_zero f (fun h => hbad ⟨hs z (hy.trans inf_le_left) h,inf_le_right⟩)
    rfl
  have ht : collect c d x = d x := by
    unfold collect
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact ite_eq_left (inf_eq_left.mpr hx)
    intro y _ hne
    split
    · next he =>
      have hxy : x ≤ y := he ▸ (show c y ≤ y from inf_le_left)
      exact difference_zero f (fun h => (hlt y (lt_of_le_of_ne hxy hne.symm) h).ne he.symm)
    rfl
  exact ht.symm.trans (recover_from h hz)
end

section
variable [SemilatticeSup α] [Fintype α]

theorem difference_vanish (s : α → Prop) (f : α → R) (a : α)
    (hs : ∀ x, s x → s (x ⊔ a)) (hf : ∀ x, s x → f x = f (x ⊔ a))
    (x : α) (hx : ¬ a ≤ x) : difference s f x = 0 := by
  induction x using (wellFounded_gt (α:=α)).induction with
  | h x ih =>
    by_cases h : s x
    · have he : strictUpper (difference s f) x = upper (difference s f) (x ⊔ a) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hay : a ≤ y
        · have ht : x < y ↔ x ⊔ a ≤ y := by
            refine ⟨fun h => sup_le h.le hay,fun h => lt_of_le_of_ne (le_sup_left.trans h) ?_⟩
            exact fun e => hx (e.symm ▸ hay)
          rw [ht]
        have hn : ¬ x ⊔ a ≤ y := fun hl => hay (le_sup_right.trans hl)
        rw [ite_eq_right hn]
        split
        · next hy => exact ih y hy hay
        rfl
      rw [difference_eq s f x,ite_eq_left h,he,upper_difference f (hs x h),hf x h,sub_self]
    exact difference_zero f h
end

end AWC.Block
