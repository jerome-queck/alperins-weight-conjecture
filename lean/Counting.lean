-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.FillingReduction

/-! # Generating tuples for a punctured torus

Theorem 1.1 of the companion. The proof starts with the sphere comparison
and the rigid family, before the reduction to Alperin's weight formula.
-/

@[expose] public section
namespace AWC

universe u

theorem cover_comparison : CoverComparison.{u} :=
  comparison_of_complex (complex_of_sphere Sphere.systems sphere_existence)

theorem generating_tuple_divisibility_at (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [Finite G] (hc : CoreFree p G) (b s : ℕ)
    (h : Ell.threshold p b (Nat.card G) ≤ s) :
    p^((Nat.card G).factorization p + b) ∣ generatingCount p (p^s) G :=
  generating_tuple_divisibility_of_comparison cover_comparison p G hc b s h

theorem generating_tuple_divisibility (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [Finite G] (hc : CoreFree p G) (b s : ℕ) :
    ∃ e ≥ s, p^b ∣ generatingCount p (p^e) G :=
  ⟨max s _, le_max_left _ _, (pow_dvd_pow _ (Nat.le_add_left _ _)).trans
    (generating_tuple_divisibility_at p G hc b _ (le_max_right _ _))⟩

end AWC

#print axioms AWC.cover_comparison
#print axioms AWC.generating_tuple_divisibility_at
#print axioms AWC.generating_tuple_divisibility
