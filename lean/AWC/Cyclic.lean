-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import TauCeti.Algebra.Algebra.PPowerCommutator.Basic
public import TauCeti.GroupTheory.PGroup.FixedPointSum
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Vector
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Cyclic functionals in characteristic p

A cyclic linear functional kills additive commutators. Tau Ceti proves
that taking a p-power is additive modulo those commutators.
-/

@[expose] public section
noncomputable section
namespace AWC
open MulAction Equiv TauCeti
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

section
variable {A : Type*} [Ring A] [Algebra k A]

def cyclicPower (f : A →ₗ[k] k) (hf : ∀ a b, f (a*b) = f (b*a)) (s : ℕ) : A →+ k where
  toFun x := f (x ^ (p^s))
  map_zero' := by rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]
  map_add' x y := by
    have h := (commutatorSubmodule_le_ker_iff f).mpr hf
      (add_pow_char_pow_sub_mem_commutatorSubmodule p k x y s)
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero, map_add] at h

end

/-! ## Restricting invariant sums to fixed points -/

theorem sum_vanish_module (k : Type*) [Field k] [CharP k p] {V X P : Type*}
    [AddCommGroup V] [Module k V] [Fintype X] [Group P] [MulAction P X]
    (hP : IsPGroup p P) (f : X → V) (hf : ∀ g : P, ∀ x, f (g • x) = f x)
    (hz : ∀ x ∈ fixedPoints P X, f x = 0) : ∑ x, f x = 0 := by
  classical
  rw [hP.sum_eq_sum_fixedPoints_of_nsmul_eq_zero
    (fun v => by rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]) f hf]
  exact Finset.sum_eq_zero fun x hx => hz x (Finset.mem_filter.mp hx).2

theorem perm_sum_fixed {X : Type*} [Fintype X] (σ : Perm X) {s : ℕ} (hσ : σ ^ p ^ s = 1)
    (f : X → k) (hf : ∀ x, f (σ x) = f x) [DecidableEq X] :
    ∑ x, f x = ∑ x, if σ x = x then f x else 0 := by
  rw [σ.sum_eq_sum_filter_apply_eq_self_of_pow_eq_one hσ
    (fun v : k => by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]) f hf, Finset.sum_filter]

open Subgroup MulAction

variable {G : Type*} [Group G]

theorem normalizes_centralizer {S : Subgroup G} :
    normalizer (S : Set G) ≤ normalizer (↑(centralizer (S : Set G)) : Set G) :=
  (normal_subgroupOf_iff_le_normalizer (centralizer_le_normalizer (S : Set G))).mp inferInstance

end AWC
