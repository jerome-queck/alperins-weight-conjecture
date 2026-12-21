-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Results
public import Block.Defect

/-!
# Positive block counts with radical weights

These lemmas check finiteness, positivity and restriction to radical subgroups.
The final reports check the bounds on normalizer counts.
A p-subgroup Q is radical if N(Q)/Q has no nontrivial normal p-subgroup.
-/

@[expose] public section
open AWC AWC.Block.Character
open scoped MonoidAlgebra
noncomputable section
namespace BlockCounts
universe u
variable {p : ℕ} [Fact p.Prime]
variable {k G : Type u} [Field k] [CharP k p] [Group G] [Finite G]

theorem modular_radical (W : Weight.Pair p k G) :
    CoreFree p (Local W.1.val) :=
  coreFree_of_projective W.2

variable [IsAlgClosed k] {F : Type u} [Field F] [CharZero F] [IsAlgClosed F]

theorem ordinary_radical (σ : Integers F →+* k) (W : Ordinary.Pair p F G) :
    CoreFree p (Local W.1.val) :=
  (radical_iff W.1).mpr (radical_normalizer σ W)

abbrev Simples (B : k[G]) := {X : SimpleClass k G // act X B = 1}

abbrev RadicalWeights (p : ℕ) {B : k[G]} (h : Block.IsBlock B) :=
  {c : Weight.Classes p k G // Block.weightSelected h.central c ∧
    ∀ W : Weight.Pair p k G, Quotient.mk _ W = c → CoreFree p (Local W.1.val)}

abbrev RadicalInducing (p : ℕ) [Fact p.Prime] [CharP k p]
    (σ : Integers F →+* k) (B : k[G]) :=
  {c : Ordinary.Classes p F G // ∀ W : Ordinary.Pair p F G,
    Quotient.mk _ W = c → CoreFree p (Local W.1.val) ∧ Induces σ B W}

variable {B : k[G]}

private theorem selected_positive (h : Block.IsBlock B) : 0 < Nat.card (Simples B) := by
  obtain ⟨X, hx⟩ := h.simple
  let _ : Nonempty (Simples B) := ⟨⟨X, hx⟩⟩
  exact Nat.card_pos

theorem modular_positive (h : Block.IsBlock B) :
    Finite (Simples B) ∧ Finite (RadicalWeights p h) ∧
    0 < Nat.card (Simples B) ∧ Nat.card (Simples B) = Nat.card (RadicalWeights p h) ∧
    0 < Nat.card (RadicalWeights p h) := by
  have e : Nat.card (Simples B) = Nat.card (RadicalWeights p h) := by
    refine (blockwise_alperin_weight p k G B h).trans (Nat.card_congr ?_)
    apply (Equiv.refl _).subtypeEquiv
    exact fun _ => ⟨fun m => ⟨m, fun W _ => modular_radical W⟩, fun m => m.1⟩
  exact ⟨inferInstance, inferInstance, selected_positive h, e, e ▸ selected_positive h⟩

theorem ordinary_positive (σ : Integers F →+* k) (h : Block.IsBlock B) :
    Finite (Simples B) ∧ Finite (RadicalInducing p σ B) ∧
    0 < Nat.card (Simples B) ∧ Nat.card (Simples B) = Nat.card (RadicalInducing p σ B) ∧
    0 < Nat.card (RadicalInducing p σ B) := by
  have e : Nat.card (Simples B) = Nat.card (RadicalInducing p σ B) := by
    refine (blockwise_alperin_weight_induction p k F G σ B h).trans (Nat.card_congr ?_)
    apply (Equiv.refl _).subtypeEquiv
    exact fun _ => ⟨fun m W hW => ⟨ordinary_radical σ W, m W hW⟩, fun m W hW => (m W hW).2⟩
  exact ⟨inferInstance, inferInstance, selected_positive h, e, e ▸ selected_positive h⟩

theorem complex_reduction (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [CharP K p] [IsAlgClosed K] :
    ∃ σ : Integers ℂ →+* K, ∀ (H : Type) [Group H] [Finite H] (E : K[H]),
      Block.IsBlock E → 0 < Nat.card (RadicalInducing p σ E) ∧
      Nat.card (Simples E) = Nat.card (RadicalInducing p σ E) := by
  obtain ⟨σ⟩ := reduction_exists ℂ K
  refine ⟨σ, ?_⟩
  intro H _ _ E h
  obtain ⟨_, _, _, he, hp⟩ := ordinary_positive (p := p) σ h
  exact ⟨hp, he⟩

open Subgroup TauCeti

/-- The local count is attained by the unique block of N_G(D) with defect D inducing B. -/
theorem correspondent {B : Subalgebra.center k k[G]} {D : Subgroup G}
    (hB : IsBlockIdempotent B) (hD : IsDefectGroup k p B.val D) :
    ∃! b : Subalgebra.center k k[Block.N D],
      IsInducedBlock k (Block.N D).subtype (Block.N D).subtype_injective b B ∧
      IsDefectGroup k p b.val (D.subgroupOf (Block.N D)) ∧
      Nat.card (Simples b.val) ≤ Nat.card (Simples B.val) ∧
      (IsMulCommutative D → Nat.card (Simples b.val) = Nat.card (Simples B.val)) := by
  obtain ⟨b,hb,hd,he⟩ := hB.exists_isInducedBlock_brauerCorrespondent_eq
    (fun V _ => CategoryTheory.finrank_endomorphism_simple_eq_one k V) hD
  refine ⟨b, ⟨hb, hd, ?_⟩, fun b' h =>
    h.1.eq_of_isDefectGroup_of_normalizer_le le_rfl hb h.2.1 hd⟩
  have h := (Block.isBlock_iff B).mpr hB
  rw [← he]
  exact ⟨Block.normalizer_bound h.central h.idempotent hD, Block.abelian_defect hB hD⟩

#print axioms BlockCounts.correspondent
#print axioms BlockCounts.modular_radical
#print axioms BlockCounts.ordinary_radical
#print axioms BlockCounts.modular_positive
#print axioms BlockCounts.ordinary_positive
#print axioms BlockCounts.complex_reduction

end BlockCounts

#print axioms AWC.Block.normalizer_bound
#print axioms AWC.Block.abelian_defect
#print axioms AWC.sylow_normalizer_bound
