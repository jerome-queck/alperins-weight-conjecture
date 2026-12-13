module

public import AWC.Cyclic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Vanishing of invariant module-valued sums off the fixed points -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction

variable {G : Type*} [Group G]

theorem normalizes_centralizer {S : Subgroup G} :
    normalizer (S : Set G) ≤ normalizer (↑(centralizer (S : Set G)) : Set G) :=
  (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer (S : Set G))).mp inferInstance

theorem sum_vanish_module {p : ℕ} [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    {V X P : Type*} [AddCommGroup V] [Module k V] [Fintype X] [Group P] [MulAction P X]
    (hP : IsPGroup p P) (f : X → V) (hf : ∀ g : P, ∀ x, f (g • x) = f x)
    (hz : ∀ x ∈ fixedPoints P X, f x = 0) : ∑ x, f x = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun φ => ?_
  rw [map_sum]
  exact sum_vanish hP _ (fun g x => by rw [hf]) (fun x hx => by rw [hz _ hx,map_zero])

end AWC
