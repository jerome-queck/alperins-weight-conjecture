-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.BrauerFunctions
public import Block.NormalizerBlock
public import Block.Theorem
public import Block.TupleReduction

/-! # The ordinary blockwise count in terms of Brauer induction -/

@[expose] public section
noncomputable section
namespace AWC
open Block.Character
open scoped MonoidAlgebra
universe u
variable (p : ℕ) [Fact p.Prime] (k F G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Field F] [IsAlgClosed F] [CharZero F] [Group G] [Finite G]

/-- The blockwise count with ordinary defect-zero characters, for any fixed
reduction of the algebraic integers to the modular coefficient field. -/
theorem blockwise_alperin_weight_characters (σ : Integers F →+* k)
    (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {W : Ordinary.Classes p F G // assigned σ h.central W} :=
  (blockwise_alperin_weight p k G E h).trans (Nat.card_congr (weightCorrespondence p σ h.central))

/-- A single reduction for complex characters works for every group and every block. -/
theorem blockwise_alperin_weight_complex (K : Type) [Field K] [CharP K p] [IsAlgClosed K] :
    ∃ σ : Integers ℂ →+* K, ∀ (H : Type) [Group H] [Finite H] (E : K[H]) (h : Block.IsBlock E),
      Nat.card {X : SimpleClass K H // Block.Selected E X} =
        Nat.card {W : Ordinary.Classes p ℂ H // assigned σ h.central W} := by
  obtain ⟨σ⟩ := reduction_exists ℂ K
  exact ⟨σ,fun H _ _ => blockwise_alperin_weight_characters p K ℂ H σ⟩

/-- The ordinary weight count with the full central-character test, for every
representative of the simultaneous conjugacy class. -/
theorem blockwise_alperin_weight_induction (σ : Integers F →+* k)
    (E : k[G]) (h : Block.IsBlock E) :
    Nat.card {X : SimpleClass k G // Block.Selected E X} =
      Nat.card {c : Ordinary.Classes p F G //
        ∀ W : Ordinary.Pair p F G, Quotient.mk _ W = c → Induces σ E W} :=
  induction_of_uniform_tuples (p := p) (fun J _ _ hc b _ => by
    obtain ⟨t, ht⟩ := uniform_tuple_divisibility p J hc b
    exact ⟨t, fun s hs M _ _ => ht s hs M⟩) σ E h

/-- The same count with a radical subgroup and explicit block induction from its normalizer. -/
theorem blockwise_alperin_weight_normalizer (σ : Integers F →+* k)
    (E : Block.Center k G) (h : TauCeti.IsBlockIdempotent E) :
    Nat.card {X : SimpleClass k G // Block.Selected E.val X} =
      Nat.card {c : Ordinary.Classes p F G //
        ∀ W : Ordinary.Pair p F G, Quotient.mk _ W = c → IsBWeight σ W E} := by
  simp_rw [← induces_iff_normalizer σ _ h]
  exact blockwise_alperin_weight_induction p k F G σ E.val ((Block.isBlock_iff E).mpr h)

/-- Character form of the numerical blockwise Alperin weight conjecture. -/
theorem blockwise_alperin_weight_brauer
    (σ : Integers F →+* k) (E : Block.Center k G) (h : TauCeti.IsBlockIdempotent E) :
    Nat.card (IBr p σ E.val) =
      Nat.card {c : Ordinary.Classes p F G //
        ∀ W : Ordinary.Pair p F G, Quotient.mk _ W = c → IsBWeight σ W E} :=
  (Nat.card_congr (brauerEquiv p σ E.val).symm).trans
    (blockwise_alperin_weight_normalizer p k F G σ E h)

/-- A single reduction works for every finite group and every block at p.
The strict lower bound also rules out an infinite set hidden by Nat.card. -/
theorem blockwise_alperin_weight_brauer_complex (K : Type) [Field K] [CharP K p] [IsAlgClosed K] :
    ∃ σ : Integers ℂ →+* K, ∀ (H : Type) [Group H] [Finite H] (E : Block.Center K H), TauCeti.IsBlockIdempotent E →
      0 < Nat.card (IBr p σ E.val) ∧
      Nat.card (IBr p σ E.val) =
        Nat.card {c : Ordinary.Classes p ℂ H //
          ∀ W : Ordinary.Pair p ℂ H, Quotient.mk _ W = c → IsBWeight σ W E} := by
  obtain ⟨σ⟩ := reduction_exists ℂ K
  exact ⟨σ, fun H _ _ E h => ⟨brauer_count_pos p σ E.val ((Block.isBlock_iff E).mpr h),
    blockwise_alperin_weight_brauer p K ℂ H σ E h⟩⟩

end AWC
