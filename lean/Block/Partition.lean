-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Assignment

/-! # The block partitions of the global and local sets -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP k p]

omit [IsAlgClosed k] in
/-- A character of the centre selects a unique primitive summand. -/
private theorem unique_block (φ : Center k G →ₐ[k] k) (P : k[G] → Prop)
    (hp : ∀ z : Center k G, P z.val ↔ φ z = 1) :
    ∃! E : k[G], IsBlock E ∧ P E := by
  obtain ⟨b, ⟨hb, hφ⟩, hu⟩ := TauCeti.existsUnique_isBlockIdempotent_apply_eq_one φ
  refine ⟨b.val, ⟨(isBlock_iff b).mpr hb, (hp b).mpr hφ⟩, fun a ha => ?_⟩
  exact congrArg Subtype.val (hu (inCenter ha.1.central)
    ⟨(isBlock_iff _).mp ha.1, (hp _).mp ha.2⟩)

theorem simple_unique_block (X : SimpleClass k G) : ∃! E : k[G], IsBlock E ∧ Selected E X := by
  obtain ⟨φ, hφ⟩ := scalarCharacter X
  exact unique_block φ _ (selected_iff_scalar hφ)

theorem weight_unique_block (W : Weight.Pair p k G) :
    ∃! E : k[G], IsBlock E ∧ belongs E W := by
  obtain ⟨φ, hφ⟩ := scalarCharacter W.2.val
  exact unique_block (φ.comp (atCenter W.1.property)) _
    (fun z => selected_iff_scalar hφ (atCenter W.1.property z))

namespace Character
variable {F : Type u} [Field F] [IsAlgClosed F] [CharZero F]

theorem ordinary_unique_block (σ : Integers F →+* k) (W : Ordinary.Pair p F G) :
    ∃! E : k[G], IsBlock E ∧ Induces σ E W := by
  obtain ⟨Y,hY⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
  have m := (matches_iff σ Y _).mpr hY
  have h (E : k[G]) (he : IsBlock E) :
      Induces σ E W ↔ belongs E (p := p) ⟨W.1,Y⟩ :=
    (assigned_iff_induces σ he W).symm.trans (assignment_iff (Q := W.1) (Y := Y) he.central m)
  obtain ⟨E,⟨he,hw⟩,hu⟩ := weight_unique_block (p := p) (k := k) (G := G) ⟨W.1,Y⟩
  exact ⟨E,⟨he,(h E he).mpr hw⟩,fun a ha => hu a ⟨ha.1,(h a ha.1).mp ha.2⟩⟩

end Character

end AWC.Block
