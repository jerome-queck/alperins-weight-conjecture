-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Assignment
public import Block.Induction
public import Block.TupleOrbits

/-!
# The group-theoretic reduction at a fixed prime

Assume just the uniform orbit counts of Theorem 3.1 in the September preprint.
They imply the central-idempotent equality, as in Proposition 3.14 there.
This module does not import the geometric proof of the hypothesis.
-/

@[expose] public section
noncomputable section
namespace AWC
open Block Block.Tuples MulAction Filter
open scoped MonoidAlgebra Classical
universe u

private theorem valid_labels {J : Type u} [Group J] {p n : ℕ} {M : Multiset (ConjClasses J)}
    (a : Prescribed p n M) : M.card = n ∧ ∀ g : J, ConjClasses.mk g ∈ M → p ∣ orderOf g := by
  rw [← a.property.2.2]
  refine ⟨by simp [labels, Multiset.card_sum], ?_⟩
  intro g hg
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hg
  rw [order_congr (Multiset.mem_singleton.mp hi)]
  exact a.property.2.1 i

/-- Only multisets of the prescribed size and of p-singular classes are tested. -/
def UniformTuples (p : ℕ) : Prop :=
  ∀ (J : Type u) [Group J] [Finite J], pCore p J = ⊥ → ∀ b : ℕ, 0 < b →
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ M : Multiset (ConjClasses J),
      M.card = p^s → (∀ g : J, ConjClasses.mk g ∈ M → p ∣ orderOf g) →
      p^b ∣ Nat.card (orbitRel.Quotient J (Prescribed p (p^s) M))

variable {p : ℕ}

/-- A coefficient counts actual tuples. Each orbit contributes the same
factor, so divisibility of orbit counts passes to the coefficient. -/
theorem criterion_of_uniform_tuples (h : UniformTuples.{u} p) : CriterionAt.{u} p := by
  intro G _ _ _ R _ _ _ d hc hs b j
  have good (J : Subgroup G) :
      ∀ᶠ s : ℕ in atTop, CoreFree p J → (p : R)^b ∣ total (p^s) d J := by
    by_cases hJ : CoreFree p J
    · obtain ⟨t, ht⟩ := h J (pCore_eq_bot_iff.mpr hJ) (b+1) (by omega)
      filter_upwards [eventually_ge_atTop t] with s hst _
      rw [← total_cut]
      apply eval_dvd (cut_central J hc) (support_cut hs J)
      rw [← Nat.cast_pow, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_dvd_iff_dvd_coeff]
      intro m
      rw [← m.toMultiset_toFinsupp, coeff_total, Int.natCast_dvd_natCast]
      rcases isEmpty_or_nonempty (Prescribed p (p^s) m.toMultiset) with he | ha
      · simp
      obtain ⟨hn, hp⟩ := valid_labels ha.some
      rw [card_orbits]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow p (Nat.le_succ b)).trans (ht s hst _ hn hp)) _
    exact Eventually.of_forall fun _ h' => (hJ h').elim
  obtain ⟨s, hsj, hgood⟩ := ((eventually_ge_atTop j).and (eventually_all.mpr good)).exists
  exact ⟨s, hsj, total (p^s) d, partition (p^s) d, hgood⟩

theorem blockwise_of_uniform_tuples [Fact p.Prime] (h : UniformTuples.{u} p)
    {k G : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Group G] [Finite G]
    {E : k[G]} (he : Central E) (hi : IsIdempotentElem E) :
    Nat.card {X : SimpleClass k G // Selected E X} =
      Nat.card {c : Weight.Classes p k G // weightSelected he c} :=
  blockwise_of_criterion p (criterion_of_uniform_tuples h) he hi

open Block.Character

/-- The reduction with the ordinary characters and whole-centre test of Theorem 1.1. -/
theorem induction_of_uniform_tuples [Fact p.Prime] (counts : UniformTuples.{u} p)
    {k F G : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    [Field F] [IsAlgClosed F] [CharZero F] [Group G] [Finite G]
    (σ : Integers F →+* k) (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {c : Ordinary.Classes p F G //
        ∀ W : Ordinary.Pair p F G, Quotient.mk _ W = c → Induces σ E W} := by
  refine (blockwise_of_uniform_tuples counts h.central h.idempotent).trans ?_
  refine (Nat.card_congr (weightCorrespondence p σ h.central)).trans ?_
  apply Nat.card_congr
  apply (Equiv.refl _).subtypeEquiv
  intro c
  constructor
  · intro m W e
    exact (weight_induction σ h W).mp (e.symm ▸ m)
  · intro m
    induction c using Quotient.inductionOn with
    | _ W => exact (weight_induction σ h W).mpr (m W rfl)

end AWC
