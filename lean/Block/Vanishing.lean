-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Cancellation

/-! # The nonidentity p-sections on a chain -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Poset
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

section
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {E : k[G]}

def Lmass (E : k[G]) (P H : Subgroup G) := Nat.card H * simpleCount (mark P H E)

def Kmass (E : k[G]) (P H : Subgroup G) := Nat.card H * K (mark P H E)

def Smass (p : ℕ) (E : k[G]) (x : G) (P H : Subgroup G) :=
  if PElem p x ∧ x ≠ 1 ∧ x ∈ H then Lmass E (P ⊔ zpowers x) (H ⊓ Z x) else 0

omit [Finite G] in
theorem C_sup (P Q : Subgroup G) : C (P ⊔ Q) = C P ⊓ C Q := by
  exact le_antisymm (le_inf (centralizer_le (show P ≤ P ⊔ Q from le_sup_left))
    (centralizer_le (show Q ≤ P ⊔ Q from le_sup_right)))
    (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right)))

omit [Finite G] in
theorem Z_subgroup (x : H) : Z x = (Z x.val).subgroupOf H := by
  ext t
  rw [Z,Z,mem_subgroupOf,mem_centralizer_singleton_iff,mem_centralizer_singleton_iff]
  exact ⟨fun h => congrArg Subtype.val h.eq,fun h => Subtype.ext h.eq⟩

def zIso (x : H) : Z x ≃* (H ⊓ Z x.val : Subgroup G) :=
  (MulEquiv.subgroupCongr ((Z_subgroup x).trans (inf_subgroupOf_left (Z x.val) H).symm)).trans
    (subgroupOfEquivOfLe inf_le_left)

theorem cut_Z_mark (p : ℕ) [Fact p.Prime] [CharP k p] (x : H) (E : k[G]) (P : Subgroup G) :
    simpleCount (cut (Z x) (mark P H E)) =
      simpleCount (mark (P ⊔ zpowers x.val) (H ⊓ Z x.val) E) := by
  apply simpleCount_coeff p (zIso x)
  intro y
  rw [cut_coeff,mark_coeff,mark_coeff,C_sup,C_zpowers]
  change _ = if y.val.val ∈ C P ⊓ Z x.val then E.coeff y.val.val else 0
  have hy : y.val.val ∈ Z x.val := (zIso x y).property.2
  rw [mem_inf,and_iff_left hy]

theorem singular_incl (p : ℕ) [Fact p.Prime] [CharP k p] (x : H) (E : k[G]) (P : Subgroup G) :
    singular p (mark P H E) x = Smass p E x.val P H := by
  have hx : x.val ≠ 1 ↔ x ≠ 1 := ⟨fun h e => h (congrArg Subtype.val e),
    fun h e => h (Subtype.ext e)⟩
  rw [singular,Smass,Lmass,Nat.card_congr (zIso x).toEquiv,cut_Z_mark p]
  have ht : PElem p x.val ∧ x.val ≠ 1 ∧ x.val ∈ H ↔ PElem p x ∧ x ≠ 1 := by
    simp only [pelem_coe,x.property,hx,and_true]
  split <;> split <;> first | rfl | tauto

theorem section_at (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] [Fintype G]
    (he : Central E) (hi : IsIdempotentElem E) (h : State p P H) :
    Kmass E P H = Lmass E P H + ∑ x : G, Smass p E x P H := by
  let _ := Fintype.ofFinite H
  rw [Kmass,Lmass,section_mass p (mark_central h.upper he) (mark_idem h.group h.cent he hi)]
  apply congrArg (Nat.card H * simpleCount (mark P H E) + ·)
  apply Fintype.sum_of_injective H.subtype H.subtype_injective
  · exact fun x hx => ite_eq_right (fun hx' => hx ⟨⟨x,hx'.2.2⟩,rfl⟩)
  · exact fun x => singular_incl p x E P

end

/-! ## Vanishing of the nonidentity p-sections at the empty chain -/

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [Group G] [Finite G]
    [Fintype (Subgroup G)]

theorem cancel_center {R : Type*} [AddCommGroup R] {D B : Subgroup G}
    (hd : D ≠ ⊥) (hD : IsPGroup p D) (hn : B ≤ N D) (v : Subgroup G → Subgroup G → R) :
    Cancels p (fun P H => if D ≤ H then v (P ⊔ D) (H ⊓ B) else 0) := by
  choose w hw using fun P => lower_expansion (v P)
  let a (J P H : Subgroup G) :=
    if J ≤ B ∧ J ⊔ D ≤ H then w (P ⊔ D) J else 0
  have hc (J : Subgroup G) : Cancels p (a J) := by
    by_cases hj : J ≤ B
    · apply (cancel_single (fun P => w (P ⊔ D) J) hD hd
        (show D ≤ J ⊔ D from le_sup_right) (sup_le (hj.trans hn) le_normalizer)
        (by intro Q _; simp)).congr
      intro P H _
      simp [a,hj]
    exact cancel_zero.congr fun _ _ _ => by simp [a,hj]
  refine (cancel_sum a hc).congr ?_
  intro P H _
  by_cases hh : D ≤ H
  · simp only [hw,a,sup_le_iff,hh,and_true,le_inf_iff]
    exact Finset.sum_congr rfl fun J _ => by split <;> split <;> first | rfl | tauto
  simp [a,sup_le_iff,hh]

theorem cancel_singular (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (E : k[G]) (x : G) :
    Cancels p (fun P H => (Smass p E x P H : R)) := by
  by_cases ht : PElem p x ∧ x ≠ 1
  · have hd : zpowers x ≠ ⊥ := fun h => ht.2 (mem_bot.mp (h ▸ mem_zpowers x))
    have hn : Z x ≤ N (zpowers x) := (C_zpowers x).ge.trans (centralizer_le_normalizer _)
    apply (cancel_center hd (group_zpowers ht.1) hn (fun P H => (Lmass E P H : R))).congr
    intro P H _
    by_cases hx : x ∈ H
    · rw [ite_eq_left (zpowers_le.mpr hx),Smass,ite_eq_left ⟨ht.1,ht.2,hx⟩]
    rw [ite_eq_right (mt zpowers_le.mp hx),Smass,ite_eq_right (fun h => hx h.2.2),Nat.cast_zero]
  apply cancel_zero.congr
  intro P H _
  rw [Smass,ite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),Nat.cast_zero]

theorem cancel_sections (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] (R : Type*) [CommRing R]
    {E : k[G]} (he : Central E) (hi : IsIdempotentElem E) :
    Cancels p (fun P H => (Kmass E P H : R) - Lmass E P H) := by
  let _ := Fintype.ofFinite G
  apply (cancel_sum (fun x P H => (Smass p E x P H : R)) (cancel_singular p R E)).congr
  intro P H h
  rw [section_at p he hi h,Nat.cast_add,Nat.cast_sum,add_sub_cancel_left]

end AWC.Block
