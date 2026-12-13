module

public import AWC.Symmetric

/-! # Reduction of elementary symmetric expressions -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Finset
variable {E L Γ ι : Type*} [Field E] [Field L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation E Γ}


theorem prod_integral {t : Finset ι} {f : ι → E} (h : ∀ i ∈ t, v (f i) ≤ 1) :
    v (∏ i ∈ t, f i) ≤ 1 := by
  rw [map_prod]
  exact prod_le_one h

namespace Reduction
variable (r : Reduction v L) {t : Finset ι} {f : ι → E}

theorem sum (h : ∀ i ∈ t, v (f i) ≤ 1) :
    r.red (∑ i ∈ t, f i) = ∑ i ∈ t, r.red (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht (j) (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,r.add (h _ (Finset.mem_insert_self _ _))
      (v.map_sum_le ht),ih ht]

theorem prod (h : ∀ i ∈ t, v (f i) ≤ 1) :
    r.red (∏ i ∈ t, f i) = ∏ i ∈ t, r.red (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [r.one]
  | @insert i t hi ih =>
    have ht (j) (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,r.mul (h _ (Finset.mem_insert_self _ _))
      (prod_integral ht),ih ht]

end Reduction

open Curve
variable [Fintype ι] {f : ι → E}

theorem sym_integral (h : ∀ i, v (f i) ≤ 1) (n : ℕ) : v (sym f n) ≤ 1 :=
  v.map_sum_le fun _ _ => prod_integral fun i _ => h i

theorem Reduction.sym (r : Reduction v L) (h : ∀ i, v (f i) ≤ 1) (n : ℕ) :
    r.red (Curve.sym f n) = Curve.sym (r.red ∘ f) n := by
  unfold Curve.sym
  rw [r.sum (fun t _ => prod_integral (fun i _ => h i))]
  exact sum_congr rfl fun t _ => r.prod (fun i _ => h i)

end AWC.Valued
