module

public import AWC.LocalTerm

/-!
# A subgroup-lattice reduction of the numerical conjecture

For each Q ≠ 1 in a group with trivial p-core, N_G(Q) is proper.
Its entire contribution for H depends only on H ∩ N_G(Q).
Taking the top Möbius coefficient therefore eliminates *all* such Q.
Only the simple and projective-simple counts of actual subgroups remain.
-/

@[expose] public section

noncomputable section
namespace AWC
open Subgroup
universe u
variable {p : ℕ} {G : Type u} [Group G] [Finite G]
variable (k : Type u) [Field k]

/-- Integer difference between the two group-order-scaled counts. -/
def discrepancy (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] : ℤ :=
  (Nat.card G : ℤ) * l k G - mass p k G

theorem discrepancy_zero : discrepancy p k G = 0 ↔ Holds p k G := by
  rw [discrepancy, sub_eq_zero, ← Nat.cast_mul, Int.natCast_inj]
  rfl

/-- |G| times the number of nonprojective isomorphism classes of simples. -/
def nonprojectiveMass (k G : Type u) [Field k] [Group G] [Finite G] : ℤ :=
  (Nat.card G : ℤ) * ((l k G : ℤ) - z k G)

/-- The coefficient left after subgroup Möbius inversion. -/
def obstruction (k G : Type u) [Field k] [Group G] [Finite G] : ℤ :=
  sieve (fun H : Subgroup G => nonprojectiveMass k H)

theorem sieve_mass (hc : CoreFree p G) :
    sieve (fun H : Subgroup G => (mass p k H : ℤ)) =
      sieve (fun H : Subgroup G => (Nat.card H : ℤ) * z k H) := by
  classical
  let _ := Fintype.ofFinite (PSub p G)
  have he : (fun H : Subgroup G => (mass p k H : ℤ)) =
      fun H => ∑ Q : PSub p G, term k Q.val H := funext (fun H => mass_as_sum k p H)
  let Q₀ : PSub p G := ⟨⊥, IsPGroup.of_bot⟩
  rw [he, sieve_sum (fun Q : PSub p G => term k Q.val),
    Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ _)]
  · exact congrArg sieve (funext (term_bot k))
  · intro Q _ hn
    have hp : normalizer (Q.val : Set G) ≠ ⊤ := fun h =>
      hn (Subtype.ext (hc Q.val (normalizer_eq_top_iff.mp h) Q.property))
    exact sieve_meet _ hp _ (term_inter k Q.val)

theorem obstruction_eq_sieve (hc : CoreFree p G) :
    obstruction k G = sieve (fun H : Subgroup G => discrepancy p k H) := by
  unfold obstruction discrepancy nonprojectiveMass
  simp only [mul_sub, sieve_sub, sieve_mass k hc]

variable [Fact p.Prime] [CharP k p]

theorem holds_congr {H : Type u} [Group H] [Finite H] (e : G ≃* H) :
    Holds p k G ↔ Holds p k H :=
  holds_iff_of_pKernel k e.toMonoidHom e.surjective
    (IsPGroup.ker_isPGroup_of_injective e.injective)

theorem holds_of_obstruction
    (h : ∀ (X : Type u) [Group X] [Finite X],
      CoreFree p X → p ∣ Nat.card X → obstruction k X = 0) : Holds p k G := by
  classical
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hd : p ∣ Nat.card G
    · by_cases hc : CoreFree p G
      · have ht := h G hc hd
        rw [obstruction_eq_sieve k hc, sieve_top_of_vanish] at ht
        · exact (holds_congr k Subgroup.topEquiv).mp ((discrepancy_zero k).mp ht)
        · intro H hne
          have hlt : Nat.card H < n := by
            rw [← hn, ← Subgroup.card_top (G := G)]
            exact Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hne)
          exact (discrepancy_zero k).mpr (ih _ hlt rfl)
      · unfold CoreFree at hc
        push Not at hc
        obtain ⟨P, hnorm, hP, hne⟩ := hc
        apply (holds_quotient_iff k P hP).mpr
        have hlt : Nat.card (G ⧸ P) < n := by
          rw [← hn, P.card_eq_card_quotient_mul_card_subgroup]
          simpa using Nat.mul_lt_mul_of_pos_left (P.one_lt_card_iff_ne_bot.mpr hne)
            (Nat.card_pos (α := G ⧸ P))
        exact ih _ hlt rfl
    · exact holds_of_coprime k hd

/-- An exact reformulation over a fixed field, with no chain or block data. -/
theorem all_iff_obstruction :
    (∀ (X : Type u) [Group X] [Finite X], Holds p k X) ↔
    (∀ (X : Type u) [Group X] [Finite X],
      CoreFree p X → p ∣ Nat.card X → obstruction k X = 0) := by
  constructor
  · intro h X _ _ hc _
    rw [obstruction_eq_sieve k hc]
    have hz (H : Subgroup X) : discrepancy p k H = 0 := (discrepancy_zero k).mpr (h H)
    simp [sieve, hz]
  · intro h X _ _
    exact holds_of_obstruction k h

theorem alperin_iff_obstruction :
    AlperinWeight.{u} ↔
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]
      (X : Type u) [Group X] [Finite X],
      CoreFree p X → p ∣ Nat.card X → obstruction k X = 0 := by
  constructor
  · intro h p hp k _ _ _ X _ _
    exact (all_iff_obstruction (p := p) k).mp (fun H _ _ => h p k H) X
  · intro h p hp k G _ _ _ _ _
    exact holds_of_obstruction k (h p k)

end AWC
