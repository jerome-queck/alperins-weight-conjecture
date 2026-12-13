module

public import Block.Cancellation

/-! # The nonidentity p-sections on a chain -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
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

end AWC.Block
