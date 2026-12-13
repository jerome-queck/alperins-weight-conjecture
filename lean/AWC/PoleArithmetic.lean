module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Counting the extra sections at a marked point

For a purely inseparable extension of degree d, take a power Q of the
characteristic divisible by every ramification index. Allow an extra pole
of order ⌊ar/Q⌋ in the coefficient corresponding to exponent a. The sum
of the extra dimensions is exactly Q/2 times the contribution d−f.
-/

@[expose] public section
namespace AWC.Curve
open Finset

theorem sum_quotients {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∑ a ∈ range (k*r), a/k = k * ∑ j ∈ range r, j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    exact (sum_congr rfl (g := fun _ => r) fun i hi => by
      rw [Nat.mul_add_div hk,Nat.div_eq_of_lt (mem_range.mp hi),add_zero]).trans (by simp)

theorem pole_sum {Q r f d : ℕ} (hr : r ∣ Q) (hq : Q ≠ 0) (hf : r*f=d) :
    2 * ∑ a ∈ range Q, (a*r/Q)*f = Q * (d-f) := by
  obtain ⟨k,hk⟩ := hr
  rw [mul_comm] at hk
  subst Q d
  have h := mul_ne_zero_iff.mp hq
  simp_rw [Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero h.2)]
  rw [← sum_mul, sum_quotients (Nat.pos_of_ne_zero h.1),
    ← show (r-1)*f = r*f-f by rw [Nat.sub_mul, one_mul]]
  calc
    _ = k * ((∑ j ∈ range r, j) * 2) * f := by ring
    _ = _ := by rw [sum_range_id_mul_two]; ring

theorem gain {I : Type*} [Fintype I] (r f : I → ℕ) {d Q : ℕ} (hq : Q ≠ 0)
    (hr : ∀ i, r i ∣ Q) (hf : ∀ i, r i * f i = d) :
    2 * ∑ i, ∑ a ∈ range Q, (a*r i/Q)*f i = Q * ∑ i, (d - f i) := by
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => pole_sum (hr i) hq (hf i)

theorem genus_bound {I : Type*} [Fintype I] (r f : I → ℕ) {d Q N D B b : ℕ}
    (hq : Q ≠ 0) (hb : b ≠ 0) (hr : ∀ i, r i ∣ Q) (hf : ∀ i, r i * f i = d)
    (ν : ℤ) (hB : 2*(B : ℤ) + ν = 2*N*D*d)
    (h : b * (Q*B + ∑ i, ∑ a ∈ range Q, (a*r i/Q)*f i) ≤ b*d * ((N+1)*Q*D)) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + 2*D*d := by
  rw [mul_assoc b d] at h
  have hh := Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hb)
  have h₂ := Nat.mul_le_mul_left 2 hh
  rw [mul_add, gain r f hq hr hf] at h₂
  have h₃ : Q * (2*B + ∑ i, (d-f i)) ≤ Q * (2*d*((N+1)*D)) := by
    convert h₂ using 1 <;> ring
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (Nat.pos_of_ne_zero hq)
  have h₅ : 2*(B : ℤ) + (∑ i, ((d-f i : ℕ) : ℤ)) ≤ 2*d*((N+1)*D) := by exact_mod_cast h₄
  linarith

end AWC.Curve
