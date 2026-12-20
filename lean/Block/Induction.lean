-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.MassChain

/-! # Reduction of blockwise Alperin to weighted image divisibility -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] {E : k[G]}

omit [IsAlgClosed k] in
theorem holds_root_iff (E : k[G]) : Holds p (mark ⊥ ⊤ E) ↔ Holds p E := by
  have hk : IsPGroup p (topEquiv (G := G)).toMonoidHom.ker := by
    rw [MonoidHom.ker_eq_bot _ topEquiv.injective]
    exact IsPGroup.of_bot
  rw [holds_iff_of_pKernel (topEquiv (G := G)).toMonoidHom topEquiv.surjective hk,mark_bot,
    push_coeff topEquiv (cut ⊤ E) E (fun x => cut_coeff ⊤ E x)]

theorem holds_of_criterion (p : ℕ) [Fact p.Prime] [CharP k p] (c : CriterionAt.{u} p)
    (he : Central E) (hi : IsIdempotentElem E) : Holds p E := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hc : CoreFree p G
    · let _ := Fintype.ofFinite (Subgroup G)
      apply (holds_root_iff E).mp
      apply holds_root c he hi
      intro P H h hp
      have ht : H ≠ ⊤ := by
        intro heq
        exact hp (hc P (normalizer_eq_top_iff.mp (top_unique (heq ▸ h.upper))) h.group)
      have hlt : Nat.card H < n := by
        rw [← hn,← card_top (G := G)]
        exact card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
      exact ih _ hlt (mark_central h.upper he) (mark_idem h.group h.cent he hi) rfl
    unfold CoreFree at hc
    push Not at hc
    obtain ⟨P,hnorm,hP,hne⟩ := hc
    let f := QuotientGroup.mk' P
    have hk : IsPGroup p f.ker := by
      dsimp only [f]
      rw [QuotientGroup.ker_mk']
      exact hP
    apply (holds_iff_of_pKernel f (QuotientGroup.mk'_surjective P) hk E).mpr
    have hlt : Nat.card (G ⧸ P) < n := by
      rw [← hn, P.card_eq_card_quotient_mul_card_subgroup]
      simpa using Nat.mul_lt_mul_of_pos_left (P.one_lt_card_iff_ne_bot.mpr hne)
        (Nat.card_pos (α := G ⧸ P))
    exact ih _ hlt (push_central f (QuotientGroup.mk'_surjective P) he) (hi.map (push f)) rfl

theorem blockwise_of_criterion (p : ℕ) [Fact p.Prime] [CharP k p] (c : CriterionAt.{u} p)
    (he : Central E) (hi : IsIdempotentElem E) :
    simpleCount E = Nat.card (WeightClasses p he) :=
  (holds_iff_card p he).mp (holds_of_criterion p c he hi)

theorem bijection_of_criterion (p : ℕ) [Fact p.Prime] [CharP k p] (c : CriterionAt.{u} p)
    (he : Central E) (hi : IsIdempotentElem E) :
    Nonempty ({X : SimpleClass k G // Selected E X} ≃ WeightClasses p he) :=
  (holds_iff_bijection p he).mp (holds_of_criterion p c he hi)

end AWC.Block
