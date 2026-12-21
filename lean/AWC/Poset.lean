-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Basic

/-! # Recovering coefficients from finite upper and lower sums -/

@[expose] public section
noncomputable section
namespace AWC.Poset
open scoped Classical

variable {α R : Type*} [PartialOrder α] [Fintype α] [AddCommGroup R]

def upper (d : α → R) (x : α) : R := ∑ y, if x ≤ y then d y else 0

def strictUpper (d : α → R) (x : α) : R := ∑ y, if x < y then d y else 0

theorem upper_eq (d : α → R) (x : α) : upper d x = d x + strictUpper d x := by
  have h (y : α) : (if x ≤ y then d y else 0) =
      (if x = y then d y else 0) + (if x < y then d y else 0) := by
    by_cases he : x = y
    · subst y; simp
    rw [ite_eq_right he,zero_add,show x < y ↔ x ≤ y from ⟨le_of_lt,fun hl => lt_of_le_of_ne hl he⟩]
  simp only [upper,strictUpper,h,Finset.sum_add_distrib,Fintype.sum_ite_eq]

def difference (s : α → Prop) (f : α → R) : α → R :=
  wellFounded_gt.fix fun x rec =>
    if s x then f x - ∑ y, if h : x < y then rec y h else 0 else 0

theorem difference_eq (s : α → Prop) (f : α → R) (x : α) :
    difference s f x = if s x then f x - strictUpper (difference s f) x else 0 := by
  conv => lhs; unfold difference; rw [WellFounded.fix_eq]
  simp only [strictUpper,difference,dite_eq_ite]

theorem difference_zero {s : α → Prop} (f : α → R) {x : α} (hx : ¬ s x) :
    difference s f x = 0 := by
  rw [difference_eq,ite_eq_right hx]

theorem upper_difference {s : α → Prop} (f : α → R) {x : α} (hx : s x) :
    upper (difference s f) x = f x := by
  rw [upper_eq,difference_eq s f x,ite_eq_left hx,sub_add_cancel]

theorem recover_from {s : α → Prop} {f d : α → R} {x : α}
    (h : ∀ y, x ≤ y → s y → upper d y = f y)
    (hz : ∀ y, x ≤ y → ¬ s y → d y = 0) : d x = difference s f x := by
  induction x using (wellFounded_gt (α:=α)).induction with
  | h x ih =>
    rw [difference_eq]
    split
    · next hx =>
      rw [← h x le_rfl hx,upper_eq]
      have he : strictUpper d x = strictUpper (difference s f) x := by
        apply Finset.sum_congr rfl
        intro y _
        split
        · next hy =>
          exact ih y hy (fun z hz => h z (hy.le.trans hz)) (fun z hs => hz z (hy.le.trans hs))
        rfl
      rw [he,add_sub_cancel_right]
    next hx => exact hz x le_rfl hx

/-- At each point, subtract the contributions already accounted for below it.
This same operation recovers the generating counts and the weighted image sums. -/
def coefficient (f : α → R) (x : α) : R :=
  difference (α := αᵒᵈ) (fun _ => True) f x

theorem coefficient_eq {f w : α → R}
    (h : ∀ x, f x = ∑ y, if y ≤ x then w y else 0) (x : α) :
    coefficient f x = w x :=
  (recover_from (α := αᵒᵈ) (s := fun _ => True) (f := f) (x := x) (d := w)
    (fun y _ _ => (h y).symm) (fun _ _ hn => (hn trivial).elim)).symm

theorem lower_expansion (f : α → R) :
    ∃ d : α → R, ∀ x, f x = ∑ y, if y ≤ x then d y else 0 :=
  ⟨coefficient f, fun x =>
    (upper_difference (α := αᵒᵈ) f (s := fun _ => True) (x := x) trivial).symm⟩

end AWC.Poset

namespace AWC

/-- The contribution with full image. -/
def sieve {α : Type*} [PartialOrder α] [OrderTop α] [Finite α] (f : α → ℤ) : ℤ :=
  let _ := Fintype.ofFinite α
  Poset.coefficient f ⊤

end AWC
