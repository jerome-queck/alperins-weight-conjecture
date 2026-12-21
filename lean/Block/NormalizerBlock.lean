-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Partition
public import AWC.RadicalSubgroup

/-! # Brauer induction from the block containing the inflated weight character -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open MonoidAlgebra TauCeti Ordinary
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {F : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    (σ : Integers F →+* k) (W : Ordinary.Pair p F G)

/-- The block of N(Q) containing the inflation of the ordinary weight character. -/
def NormalizerBlock (b : Center k (N W.1.val)) : Prop :=
  IsBlockIdempotent b ∧ residue σ
    (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)) b.val = 1

theorem normalizer_match :
    ∃ Y : SimpleClass k (N W.1.val), Matches σ Y
      (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)) := by
  obtain ⟨Z, hz⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
  exact ⟨_, ((matches_iff σ Z _).mpr hz).inflate (π W.1.val) (QuotientGroup.mk'_surjective _)⟩

theorem normalizer_unique_block : ∃! b, NormalizerBlock σ W b := by
  obtain ⟨Y, m⟩ := normalizer_match σ W
  obtain ⟨φ, hφ⟩ := scalarCharacter Y
  refine (existsUnique_congr (fun b => ?_)).mp (existsUnique_isBlockIdempotent_apply_eq_one φ)
  exact and_congr_right fun _ => (selected_iff_scalar hφ b).symm.trans (m.selected (central_val b))

theorem induces_iff_brauer {E : Center k G} (h : IsBlockIdempotent E)
    {b : Center k (N W.1.val)} (hb : NormalizerBlock σ W b) :
    Induces σ E.val W ↔ IsInducedBlock k (N W.1.val).subtype Subtype.val_injective b E := by
  obtain ⟨Y, m⟩ := normalizer_match σ W
  obtain ⟨φ, hφ⟩ := scalarCharacter Y
  have hy := (selected_iff_scalar hφ b).mp ((m.selected (central_val b)).mpr hb.2)
  have hv (z : Center k G) :
      φ (centerComapDomain (N W.1.val).subtype Subtype.val_injective z) =
        inducedValue σ W z.val := by
    apply smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0)
    dsimp only
    rw [← hφ]
    exact (congrArg (act Y) (coe_centerComapDomain (N W.1.val).subtype
      Subtype.val_injective z)).trans (m.action (cut_central _ (central_val z)))
  constructor
  · intro hi
    obtain ⟨X, hx⟩ := ((isBlock_iff E).mpr h).simple
    obtain ⟨ψ, hψ⟩ := scalarCharacter X
    refine IsInducedBlock.of_apply_eq hb.1 h hy ((selected_iff_scalar hψ E).mp hx) fun z => ?_
    rw [hv]
    exact smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
      ((hψ z).symm.trans (hi z.val (central_val z) X hx))
  · intro hi a ha X hx
    obtain ⟨ψ, hψ⟩ := scalarCharacter X
    have he := (hi.apply_eq hy ((selected_iff_scalar hψ E).mp hx) (inCenter ha)).trans (hv _)
    exact (hψ (inCenter ha)).trans (by rw [he]; rfl)

include σ in
theorem radical_normalizer :
    pCore p (N W.1.val) = W.1.val.subgroupOf (N W.1.val) := by
  apply (radical_iff W.1).mp
  exact coreFree_of_projective ((correspondence p σ).symm W.2)

/-- A radical weight whose unique normalizer block induces E in TauCeti's sense. -/
def IsBWeight (E : Center k G) : Prop :=
  pCore p (N W.1.val) = W.1.val.subgroupOf (N W.1.val) ∧
    ∃! b, NormalizerBlock σ W b ∧ IsInducedBlock k (N W.1.val).subtype Subtype.val_injective b E

theorem induces_iff_normalizer {E : Center k G} (h : IsBlockIdempotent E) :
    Induces σ E.val W ↔ IsBWeight σ W E := by
  constructor
  · intro hi
    obtain ⟨b, hb, hu⟩ := normalizer_unique_block σ W
    exact ⟨radical_normalizer σ W, b, ⟨hb, (induces_iff_brauer σ W h hb).mp hi⟩,
      fun c hc => hu c hc.1⟩
  · rintro ⟨_, b, ⟨hb, hi⟩, _⟩
    exact (induces_iff_brauer σ W h hb).mpr hi

end AWC.Block.Character
