-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Normalizer

/-! # The two descriptions of a radical p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup
variable {G : Type*} [Group G] {p : ℕ} {K : Subgroup G}

instance pCore_normal : (pCore p G).Normal :=
  sSup_normal _ (fun _ h => h.1)

theorem pCore_p : IsPGroup p (pCore p G) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

theorem le_pCore (hn : K.Normal) (hk : IsPGroup p K) : K ≤ pCore p G :=
  le_sSup (s := {K : Subgroup G | K.Normal ∧ IsPGroup p K}) ⟨hn,hk⟩

theorem pCore_eq_bot_iff : pCore p G = ⊥ ↔ CoreFree p G := by
  exact ⟨fun h _ hn hk => eq_bot_iff.mpr ((le_pCore hn hk).trans h.le),
    fun h => h _ inferInstance pCore_p⟩

theorem CoreFree.top (hg : CoreFree p G) : CoreFree p (⊤ : Subgroup G) := by
  intro P hn hP
  let T : Subgroup G := ⊤
  have hs : Function.Surjective T.subtype := fun x => ⟨⟨x,mem_top x⟩,rfl⟩
  have he := hg _ (hn.map T.subtype hs) (hP.map T.subtype)
  exact map_injective T.subtype_injective (he.trans (Subgroup.map_bot _).symm)

universe u
theorem coreFree_of_projective {k G : Type u} [Field k] [CharP k p] [Group G] [Finite G]
    [Fact p.Prime] (Y : ProjectiveClasses k G) : CoreFree p G := by
  obtain ⟨S, _, hs⟩ := Y.property
  intro P hP hp
  by_contra hn
  exact S.not_projective P hp hn hs

/-- The equality is in the subgroup lattice of the normalizer. -/
theorem radical_iff (Q : PSub p G) :
    CoreFree p (Local Q.val) ↔
      pCore p (normalizer (Q.val : Set G)) = Q.val.subgroupOf (normalizer (Q.val : Set G)) := by
  let D := Q.val.subgroupOf (normalizer (Q.val : Set G))
  let f := QuotientGroup.mk' D
  have hk : f.ker = D := QuotientGroup.ker_mk' D
  have surj := QuotientGroup.mk'_surjective D
  have hp : IsPGroup p D := Q.property.comap_subtype
  change CoreFree p (Local Q.val) ↔ pCore p (normalizer (Q.val : Set G)) = D
  constructor
  · intro h
    refine le_antisymm ?_ (le_pCore (K := D) inferInstance hp)
    rw [← hk, ← Subgroup.map_eq_bot_iff]
    exact h _ (pCore_normal.map f surj) (pCore_p.map f)
  · intro h P hn hP
    have hc := hP.comap_of_ker_isPGroup f (by rw [hk]; exact hp)
    have hl := le_pCore (hn.comap f) hc
    rw [h, ← hk, ← Subgroup.map_eq_bot_iff, map_comap_eq_self_of_surjective surj] at hl
    exact hl

end AWC
