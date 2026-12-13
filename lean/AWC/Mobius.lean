module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Interval.Finset.Basic

/-! Möbius subtraction at the top of a finite lattice. -/

@[expose] public section
noncomputable section
namespace AWC
open Finset IncidenceAlgebra
open scoped Classical

variable {α : Type*} [SemilatticeInf α] [OrderTop α] [Finite α]

/-- The coefficient of a subgroup in the sieve for generation of the whole group. -/
def μ (x : α) : ℤ :=
  let _ := Fintype.ofFinite α
  let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  mu ℤ x ⊤

@[simp] theorem μ_top : μ (⊤ : α) = 1 := by
  let _ := Fintype.ofFinite α
  let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  exact mu_self _

theorem μ_upper [Fintype α] (x : α) :
    ∑ y : α, (if x ≤ y then μ y else 0) = if x = ⊤ then 1 else 0 := by
  let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  rw [← sum_filter]
  have h : univ.filter (x ≤ ·) = Icc x ⊤ := by ext; simp
  rw [h]
  have hμ (y : α) : μ y = mu ℤ y ⊤ := by
    let aux (L : LocallyFiniteOrder α) := @mu ℤ α _ _ _ L _ y ⊤
    exact congrArg aux (Subsingleton.elim (let _ := Fintype.ofFinite α; Fintype.toLocallyFiniteOrder) (inferInstance : LocallyFiniteOrder α))
  simp_rw [hμ]
  exact sum_Icc_mu_left x ⊤

/-- A function that only sees intersection with a proper subgroup has zero
Möbius coefficient. This lets us handle a whole normalizer term at once. -/
theorem μ_meet [Fintype α] (a : α) (ha : a ≠ ⊤) (f : α → ℤ) :
    ∑ x : α, μ x * f (x ⊓ a) = 0 := by
  let _ : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  let w (y : α) := ∑ x : α, if x ⊓ a = y then μ x else 0
  have cum (y : α) : (0 : ℤ) = ∑ z ∈ Ici y, w z := by
    unfold w
    rw [sum_comm]
    simp only [sum_ite_eq, mem_Ici, le_inf_iff]
    by_cases hy : y ≤ a
    · have hn : y ≠ ⊤ := fun h => ha (top_le_iff.mp (h ▸ hy))
      simp only [hy, and_true, μ_upper, ite_eq_right hn]
    · simp [hy]
  have zero (y : α) : w y = 0 := by
    simpa using moebius_inversion_top w (fun _ => (0 : ℤ)) cum y
  calc
    _ = ∑ x : α, ∑ y : α, if x ⊓ a = y then μ x * f y else 0 := by simp
    _ = ∑ y : α, w y * f y := by
      rw [sum_comm]
      simp only [w, sum_mul, ite_mul, zero_mul]
    _ = 0 := by simp [zero]

/-- Apply the integer sieve to arbitrary subgroup statistics. -/
def sieve (f : α → ℤ) : ℤ :=
  let _ := Fintype.ofFinite α
  ∑ x : α, μ x * f x

theorem sieve_eq [Fintype α] (f : α → ℤ) : sieve f = ∑ x : α, μ x * f x := by
  dsimp only [sieve]
  congr 2
  apply Subsingleton.elim

theorem sieve_meet (a : α) (ha : a ≠ ⊤) (f : α → ℤ)
    (h : ∀ x, f x = f (x ⊓ a)) : sieve f = 0 := by
  let _ := Fintype.ofFinite α
  rw [sieve_eq]
  exact (sum_congr rfl (fun x _ => congrArg (μ x * ·) (h x))).trans (μ_meet a ha f)

theorem sieve_sub (f g : α → ℤ) :
    sieve (fun x => f x - g x) = sieve f - sieve g := by
  simp only [sieve, mul_sub, sum_sub_distrib]

theorem sieve_sum {ι : Type*} [Fintype ι] (f : ι → α → ℤ) :
    sieve (fun x => ∑ i : ι, f i x) = ∑ i : ι, sieve (f i) := by
  simp only [sieve, mul_sum]
  rw [sum_comm]

theorem sieve_top_of_vanish (f : α → ℤ) (h : ∀ x, x ≠ ⊤ → f x = 0) :
    sieve f = f ⊤ := by
  let _ := Fintype.ofFinite α
  rw [sieve_eq, sum_eq_single_of_mem ⊤ (mem_univ _) fun x _ hx => by rw [h x hx, mul_zero],
    μ_top, one_mul]

end AWC
