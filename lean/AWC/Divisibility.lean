module

public import AWC.Pairs
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A purely finite counting criterion for the numerical weight conjecture

There are no fields or modules in the remaining assertion. For every finite
group with trivial p-core and order divisible by p, count generating tuples
with two handle elements and p^(s+2) ordered nontrivial p-elements. The
required divisibility is by p^(s+1), for every s. It suffices to obtain
arbitrarily high divisibility along a subsequence.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped Classical
universe u

theorem sieve_add {α : Type*} [SemilatticeInf α] [OrderTop α] [Finite α] (f g : α → ℤ) :
    sieve (fun H => f H + g H) = sieve f + sieve g := by
  simp only [sieve, mul_add, Finset.sum_add_distrib]

theorem sieve_mul {α : Type*} [SemilatticeInf α] [OrderTop α] [Finite α] (a : ℤ) (f : α → ℤ) :
    sieve (fun H => a * f H) = a * sieve f := by
  let _ := Fintype.ofFinite α
  rw [sieve_eq, sieve_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dvd_sieve {α : Type*} [SemilatticeInf α] [OrderTop α] [Finite α] (m : ℤ) (f : α → ℤ)
    (h : ∀ H, m ∣ f H) : m ∣ sieve f := by
  let _ := Fintype.ofFinite α
  rw [sieve_eq]
  exact Finset.dvd_sum fun H _ => dvd_mul_of_dvd_right (h H) _

def DividesAt (p : ℕ) (G : Type*) [Group G] (s : ℕ) : Prop :=
  p^(s+1) ∣ generatingCount p (p^(s+2)) G

def Unbounded (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ h : ℕ, ∃ s ≥ h, p^h ∣ generatingCount p (p^s) G

variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Group G] [Finite G]

theorem generating_congruence (hc : CoreFree p G) (s : ℕ) :
    (p : ℤ)^(s+1) ∣ (-1 : ℤ)^(p^(s+2)) * generatingCount p (p^(s+2)) G - obstruction k G := by
  let f (H : Subgroup G) := (Nat.card H : ℤ) * ((Nat.card (ConjClasses H) : ℤ) - z k H)
  have he : f = fun H : Subgroup G => singularMass p H + nonprojectiveMass k H := by
    funext H
    rw [nonprojectiveMass, brauer p k H, singularMass, ← mul_add, sub_add_sub_cancel]
  have h := dvd_sieve ((p : ℤ)^(s+1)) (fun H : Subgroup G =>
    (-1 : ℤ)^(p^(s+2)) * allCount p (p^(s+2)) H - f H) (fun H => all_congruence p s k H)
  rw [sieve_sub, sieve_mul, sieve_tuples, he, sieve_add, sieve_pairs hc, zero_add] at h
  exact h

theorem dividesAt_iff (hc : CoreFree p G) (s : ℕ) :
    DividesAt p G s ↔ (p : ℤ)^(s+1) ∣ obstruction k G := by
  have hu : IsUnit ((-1 : ℤ)^(p^(s+2))) := isUnit_one.neg.pow _
  rw [DividesAt, ← Int.natCast_dvd_natCast, Nat.cast_pow, ← hu.dvd_mul_left]
  have hd := generating_congruence (k := k) hc s
  exact ⟨fun h => by simpa using dvd_sub h hd, fun h => by simpa using dvd_add hd h⟩

omit hp [Finite G] in
theorem unbounded_of_divides (h : ∀ s, DividesAt p G s) : Unbounded p G := by
  intro n
  exact ⟨n+2, by omega, (pow_dvd_pow p n.le_succ).trans (h n)⟩

theorem obstruction_of_unbounded (hc : CoreFree p G) (h : Unbounded p G) :
    obstruction k G = 0 := by
  let m := (obstruction k G).natAbs
  obtain ⟨s, hs, hd⟩ := h (m+2)
  obtain ⟨r, hr⟩ : ∃ r, s = r+2 := ⟨s-2, by omega⟩
  subst s
  have he := generating_congruence (k := k) hc r
  have h₁ : (p : ℤ)^m ∣ (-1 : ℤ)^(p^(r+2)) * generatingCount p (p^(r+2)) G := by
    apply dvd_mul_of_dvd_right
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact (pow_dvd_pow p (by omega : m ≤ m+2)).trans hd
  have h₂ : (p : ℤ)^m ∣ obstruction k G := by
    simpa using dvd_sub h₁ ((pow_dvd_pow (p : ℤ) (by omega : m ≤ r+1)).trans he)
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h₂
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h₂ (Nat.lt_pow_self hp.out.one_lt))

theorem obstruction_iff_unbounded (hc : CoreFree p G) :
    obstruction k G = 0 ↔ Unbounded p G := by
  refine ⟨fun h => unbounded_of_divides fun s => ?_, obstruction_of_unbounded hc⟩
  rw [dividesAt_iff (k := k) hc s, h]
  exact dvd_zero _

def CountingCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G],
    CoreFree p G → p ∣ Nat.card G → Unbounded p G

def QuantitativeCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G],
    CoreFree p G → p ∣ Nat.card G → ∀ s, DividesAt p G s

theorem alperin_iff_counting : AlperinWeight.{u} ↔ CountingCriterion.{u} := by
  rw [alperin_iff_obstruction]
  constructor
  · intro h p hp G _ _ hc hd
    let K := AlgebraicClosure (ULift.{u} (ZMod p))
    exact (obstruction_iff_unbounded (k := K) hc).mp (h p K G hc hd)
  · intro h p hp k _ _ _ G _ _ hc hd
    exact obstruction_of_unbounded hc (h p G hc hd)

theorem alperin_iff_quantitative : AlperinWeight.{u} ↔ QuantitativeCriterion.{u} := by
  constructor
  · intro h p hp G _ _ hc hd s
    let K := AlgebraicClosure (ULift.{u} (ZMod p))
    rw [dividesAt_iff (k := K) hc, alperin_iff_obstruction.mp h p K G hc hd]
    exact dvd_zero _
  · intro h
    exact alperin_iff_counting.mpr fun p _ G _ _ hc hd => unbounded_of_divides (h p G hc hd)

end AWC
