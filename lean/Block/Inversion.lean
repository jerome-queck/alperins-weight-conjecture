module

public import AWC.Mobius

/-! # Inversion on a finite subposet -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function
open scoped Classical
universe u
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

theorem lower_expansion (f : α → R) :
    ∃ d : α → R, ∀ x, f x = ∑ y, if y ≤ x then d y else 0 := by
  let g : αᵒᵈ → R := fun x => f x
  let s : αᵒᵈ → Prop := fun _ => True
  exact ⟨fun x => difference s g x,fun x => (upper_difference g (s:=s) (x:=x) trivial).symm⟩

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

end AWC.Block
