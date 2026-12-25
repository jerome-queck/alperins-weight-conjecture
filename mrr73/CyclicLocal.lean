import AWC.CharacterStatement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

noncomputable section
open Subgroup Function
namespace AWC.Cyclic
universe u
variable {G H A : Type u} [Group G] [Group H] [Group A] {p : ℕ}

/-- An embedding with a specified quotient map, not necessarily onto the target.
This lets a normalizer use the same acting group as the ambient extension. -/
structure Over (G H A : Type u) [Group G] [Group H] [Group A] where
  inc : G →* H
  inj : Injective inc
  proj : H →* A
  exact : inc.range = proj.ker

namespace Over
variable (e : Over G H A)

theorem zero (x : G) : e.proj (e.inc x) = 1 := by
  change e.inc x ∈ e.proj.ker
  rw [← e.exact]
  exact ⟨x,rfl⟩

theorem contains [Finite A] [Fact p.Prime] (hp : ¬ p ∣ Nat.card A)
    (Q : PSub p H) : Q.val ≤ e.inc.range := by
  rw [e.exact, ← Subgroup.map_eq_bot_iff]
  by_contra h
  exact hp (((Q.property.map e.proj).card_eq_or_dvd.resolve_left
    ((Q.val.map e.proj).one_lt_card_iff_ne_bot.mpr h).ne').trans
      (Q.val.map e.proj).card_subgroup_dvd_card)

def subgroups [Finite A] [Fact p.Prime] (hp : ¬ p ∣ Nat.card A) :
    PSub p G ≃ PSub p H where
  toFun Q := ⟨Q.val.map e.inc, Q.property.map e.inc⟩
  invFun R := ⟨R.val.comap e.inc, R.property.comap_of_injective _ e.inj⟩
  left_inv _ := Subtype.ext (comap_map_eq_self_of_injective e.inj _)
  right_inv R := Subtype.ext (map_comap_eq_self (e.contains hp R))

variable (Q : Subgroup G)
theorem normalizes (x : G) :
    e.inc x ∈ normalizer (Q.map e.inc : Set H) ↔ x ∈ normalizer (Q : Set G) := by
  change x ∈ (normalizer (Q.map e.inc : Set H)).comap e.inc ↔ _
  rw [comap_normalizer_eq_of_le_range (Q.map_le_range e.inc), comap_map_eq_self_of_injective e.inj]

def norm : normalizer (Q : Set G) →* normalizer (Q.map e.inc : Set H) :=
  (e.inc.domRestrict (normalizer (Q : Set G))).codRestrict _ fun x => (e.normalizes Q x).mpr x.property

def onLocal : Local Q →* Local (Q.map e.inc) :=
  QuotientGroup.map _ _ (e.norm Q) fun x hx =>
    (mem_map_iff_mem e.inj).mpr (show x.val ∈ Q from hx)

theorem local_injective : Injective (e.onLocal Q) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective _ x
  change (QuotientGroup.mk' _ y) = 1
  apply (QuotientGroup.eq_one_iff y).mpr
  exact (mem_map_iff_mem e.inj).mp
    ((QuotientGroup.eq_one_iff (N := (Q.map e.inc).subgroupOf (normalizer (Q.map e.inc : Set H)))
      (e.norm Q y)).mp hx)

def localProj : Local (Q.map e.inc) →* A :=
  QuotientGroup.lift ((Q.map e.inc).subgroupOf (normalizer (Q.map e.inc : Set H))) (e.proj.comp (normalizer (Q.map e.inc : Set H)).subtype) fun x hx =>
    (show Q.map e.inc ≤ e.proj.ker by rw [← e.exact]; exact Q.map_le_range e.inc)
      (show x.val ∈ Q.map e.inc from hx)

def localOver : Over (Local Q) (Local (Q.map e.inc)) A where
  inc := e.onLocal Q
  inj := e.local_injective Q
  proj := e.localProj Q
  exact := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ w
      exact e.zero x.val
    · intro hz
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
      have hx : x.val ∈ e.inc.range := by rw [e.exact]; exact hz
      obtain ⟨g,hg⟩ := hx
      have hn := (e.normalizes Q g).mp (hg.symm ▸ x.property : e.inc g ∈ normalizer (Q.map e.inc : Set H))
      refine ⟨QuotientGroup.mk' _ (⟨g,hn⟩ : normalizer (Q : Set G)), ?_⟩
      exact congrArg (QuotientGroup.mk' ((Q.map e.inc).subgroupOf (normalizer (Q.map e.inc : Set H))))
        (show e.norm Q ⟨g,hn⟩ = x from Subtype.ext hg)

theorem local_image : (e.localOver Q).proj.range = (normalizer (Q.map e.inc : Set H)).map e.proj := by
  ext a
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact ⟨x.val,x.property,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨QuotientGroup.mk' _ (⟨x,hx⟩ : normalizer (Q.map e.inc : Set H)),rfl⟩
end Over
end AWC.Cyclic
