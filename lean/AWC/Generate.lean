-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Moment
public import AWC.Poset

/-!
# Ordered tuples and their generated subgroup

The relation (u₁⋯uₙ)x = yxy⁻¹ is equivalent to [x,y]u₁⋯uₙ = 1.
Tuples here are actual ordered tuples, with no conjugation quotient.
-/

@[expose] public section
noncomputable section
namespace AWC

section
open scoped MonoidAlgebra Classical
open MonoidAlgebra

abbrev Branch (p : ℕ) (G : Type*) [Group G] := {x : G // PElem p x ∧ x ≠ 1}

abbrev Word (p n : ℕ) (G : Type*) [Group G] := List.Vector (Branch p G) n
abbrev Data (p n : ℕ) (G : Type*) [Group G] := G × G × Word p n G

variable {p n : ℕ} {G : Type*} [Group G]

def product (w : Word p n G) : G := (w.val.map Subtype.val).prod

def relation (d : Data p n G) : Prop := product d.2.2 * d.1 = d.2.1 * d.1 * d.2.1⁻¹

def generated (d : Data p n G) : Subgroup G :=
  Subgroup.closure (insert d.1 (insert d.2.1 {u | u ∈ d.2.2.val.map Subtype.val}))

def allCount (p n : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {d : Data p n G // relation d}

def generatingCount (p n : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {d : Data p n G // relation d ∧ generated d = ⊤}

end

/-!
## Counting full images

Möbius inversion retains precisely the generating ordered tuples.
-/

open scoped Classical

section Sieve
variable {α X : Type*} [PartialOrder α] [OrderTop α] [Finite α] [Finite X]

theorem sieve_count (P : X → Prop) (L : X → α) :
    sieve (fun H : α => (Nat.card {x : X // P x ∧ L x ≤ H} : ℤ)) =
      (Nat.card {x : X // P x ∧ L x = ⊤} : ℤ) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite α
  have one (Q : X → Prop) : tally (fun _ : {x // Q x} => (1 : ℤ)) = Nat.card {x // Q x} := by
    simp [tally_sum,Nat.card_eq_fintype_card]
  refine Poset.coefficient_eq (f := fun H => (Nat.card {x : X // P x ∧ L x ≤ H} : ℤ))
    (w := fun H => (Nat.card {x : X // P x ∧ L x = H} : ℤ)) ?_ ⊤
  intro H
  simp_rw [← one]
  exact tally_by_image P L (fun _ => (1 : ℤ)) H

omit [OrderTop α] [Finite α] in
theorem restrict_count {Y : Type*} [Finite Y] (P : X → Prop) (Q : Y → Prop) (L : X → α)
    (H : α) (f : Y → X) (hi : Function.Injective f)
    (hr : ∀ x, x ∈ Set.range f ↔ L x ≤ H) (hp : ∀ y, P (f y) ↔ Q y) :
    (Nat.card {y // Q y} : ℤ) = (Nat.card {x // P x ∧ L x ≤ H} : ℤ) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [sum_count, sum_count]
  refine Fintype.sum_of_injective f hi _ _ (fun x hx => ite_eq_right ?_) (fun y => ?_)
  · exact fun h => hx ((hr _).mpr h.2)
  · simp only [hp, (hr _).mp (Set.mem_range_self y), and_true]

end Sieve

variable {G : Type*} [Group G] {p n : ℕ} (H : Subgroup G)

def branchIncl : Branch p H → Branch p G :=
  fun x => ⟨x.val.val, (pelem_coe H _).mpr x.property.1,
    fun h => x.property.2 (Subtype.ext h)⟩

theorem branchIncl_injective : Function.Injective (branchIncl (p := p) H) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Branch p G => x.val) h))

def incl : Data p n H → Data p n G :=
  fun d => (d.1.val,d.2.1.val,d.2.2.map (branchIncl H))

theorem incl_injective : Function.Injective (incl (p := p) (n := n) H) := by
  rintro ⟨x,y,w⟩ ⟨x',y',w'⟩ h
  simp only [incl, Prod.mk.injEq] at h ⊢
  exact ⟨Subtype.ext h.1, Subtype.ext h.2.1, Subtype.ext
    (List.map_injective_iff.mpr (branchIncl_injective H) (congrArg Subtype.val h.2.2))⟩

theorem relation_incl (d : Data p n H) : relation (incl H d) ↔ relation d := by
  have he : product (d.2.2.map (branchIncl H)) = H.subtype (product d.2.2) := by
    change ((d.2.2.val.map _).map _).prod = _
    rw [List.map_map, product]
    exact List.prod_map_hom d.2.2.val Subtype.val H.subtype
  unfold relation
  dsimp only [incl]
  rw [he, ← H.subtype_injective.eq_iff (a := product d.2.2 * d.1)]
  simp only [map_mul, map_inv, Subgroup.subtype_apply]

theorem generated_le (d : Data p n G) :
    generated d ≤ H ↔ d.1 ∈ H ∧ d.2.1 ∈ H ∧ ∀ u ∈ d.2.2.val, u.val ∈ H := by
  rw [generated, Subgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, List.mem_map, SetLike.mem_coe]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h u hu => h _ ⟨u,hu,rfl⟩, by rintro h _ ⟨u, hu, rfl⟩; exact h u hu⟩

theorem incl_range (d : Data p n G) : d ∈ Set.range (incl H) ↔ generated d ≤ H := by
  rw [generated_le]
  constructor
  · rintro ⟨⟨x,y,w⟩,rfl⟩
    refine ⟨x.property, y.property, fun u hu => ?_⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    exact v.val.property
  · rintro ⟨hx,hy,hw⟩
    let w := d.2.2
    let lower (a : {u // u ∈ w.val}) : Branch p H :=
      ⟨⟨a.val.val, hw _ a.property⟩, (pelem_coe H _).mp a.val.property.1,
        fun he => a.val.property.2 (congrArg Subtype.val he)⟩
    let v : Word p n H := ⟨w.val.attach.map lower, by simp [w.property]⟩
    refine ⟨(⟨d.1,hx⟩, ⟨d.2.1,hy⟩, v), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    change (w.val.attach.map lower).map (branchIncl H) = w.val
    rw [List.map_map, show branchIncl H ∘ lower = Subtype.val from rfl]
    exact List.attach_map_subtype_val _

theorem sieve_tuples (p n : ℕ) (G : Type*) [Group G] [Finite G] :
    sieve (fun H : Subgroup G => (allCount p n H : ℤ)) = (generatingCount p n G : ℤ) := by
  rw [generatingCount, ← sieve_count relation generated]
  exact congrArg sieve (funext fun H => restrict_count relation relation generated H
    (incl H) (incl_injective H) (incl_range H) (relation_incl H))

end AWC
