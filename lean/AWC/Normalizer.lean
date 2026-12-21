-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Projective
public import Mathlib.GroupTheory.Nilpotent

/-! The local groups under passage to a quotient. -/

@[expose] public section
noncomputable section

namespace AWC
open Subgroup
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

/-- A p-subgroup with any weight above it contains every normal p-subgroup.
The key strict inclusion is the normalizer condition in QP. -/
theorem local_z_zero [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Finite G]
    {Q P : Subgroup G} [P.Normal] (hQ : IsPGroup p Q) (hP : IsPGroup p P)
    (hn : ¬ P ≤ Q) : z k (Local Q) = 0 := by
  let N := normalizer (Q : Set G)
  let D := P.subgroupOf N
  let f := QuotientGroup.mk' (Q.subgroupOf N)
  have hD : D.Normal := (inferInstance : P.Normal).comap N.subtype
  have : (D.map f).Normal := hD.map f (QuotientGroup.mk'_surjective _)
  have hpD : IsPGroup p D := hP.comap_subtype
  apply z_of_normal k (D.map f) (hpD.map f)
  rw [ne_eq, Subgroup.map_eq_bot_iff, show f.ker = Q.subgroupOf N from QuotientGroup.ker_mk' _]
  intro ht
  let U := Q ⊔ P
  have hnil : Group.IsNilpotent U := (hQ.to_sup_of_normal_right hP).isNilpotent
  have hproper : Q.subgroupOf U < ⊤ := lt_top_iff_ne_top.mpr fun h =>
    hn (le_sup_right.trans (subgroupOf_eq_top.mp h))
  have hlt := Group.normalizerCondition_of_isNilpotent _ hproper
  rw [← subgroupOf_normalizer_eq (show Q ≤ U from le_sup_left)] at hlt
  apply hlt.not_ge
  rintro ⟨x, hx⟩ hnorm
  change x ∈ N at hnorm
  change x ∈ Q
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hx
  have hbN : b ∈ N := by
    simpa using N.mul_mem (N.inv_mem (le_normalizer ha)) hnorm
  exact Q.mul_mem ha (ht (show (⟨b, hbN⟩ : N) ∈ D from hb))

/-- Restricting a surjection to normalizers of inverse images. -/
def onNormalizer (f : G →* H) (hf : Function.Surjective f) (Q : Subgroup H) :
    normalizer (Q.comap f : Set G) →* normalizer (Q : Set H) :=
  (f.domRestrict (normalizer (Q.comap f : Set G))).codRestrict (normalizer (Q : Set H)) fun x => by
    exact (show x.val ∈ (normalizer (Q : Set H)).comap f by
      rw [comap_normalizer_eq_of_surjective Q hf]
      exact x.property)

theorem onNormalizer_surjective (f : G →* H) (hf : Function.Surjective f) (Q : Subgroup H) :
    Function.Surjective (onNormalizer f hf Q) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨⟨x, by rw [← comap_normalizer_eq_of_surjective Q hf]; exact hy⟩, rfl⟩

/-- N_G(f⁻¹Q)/f⁻¹Q ≃ N_H(Q)/Q. -/
def localComapEquiv (f : G →* H) (hf : Function.Surjective f) (Q : Subgroup H) :
    Local (Q.comap f) ≃* Local Q := by
  let π := QuotientGroup.mk' (Q.subgroupOf (normalizer (Q : Set H)))
  refine QuotientGroup.liftEquiv _ (φ := π.comp (onNormalizer f hf Q))
    ((QuotientGroup.mk'_surjective _).comp (onNormalizer_surjective f hf Q)) ?_
  ext x
  exact (QuotientGroup.eq_one_iff (N := Q.subgroupOf (normalizer (Q : Set H))) (onNormalizer f hf Q x)).symm

theorem card_source (f : G →* H) (hf : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * Nat.card H := by
  rw [f.ker.card_eq_card_quotient_mul_card_subgroup, mul_comm,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]

theorem card_preimage [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (Q : Subgroup H) : Nat.card (Q.comap f) = Nat.card f.ker * Nat.card Q := by
  apply Nat.eq_of_mul_eq_mul_left Q.index_pos
  rw [← Q.index_comap_of_surjective hf, index_mul_card, card_source f hf,
    index_comap_of_surjective _ hf, mul_left_comm, index_mul_card]

theorem card_normalizer_preimage [Finite G] [Finite H] (f : G →* H)
    (hf : Function.Surjective f) (Q : Subgroup H) :
    Nat.card (normalizer (Q.comap f : Set G)) = Nat.card f.ker * Nat.card (normalizer (Q : Set H)) := by
  rw [← comap_normalizer_eq_of_surjective Q hf, card_preimage f hf]

/-- N_G(1)/1 is naturally G. -/
def localBotEquiv : Local (⊥ : Subgroup G) ≃* G := by
  let N := normalizer ((⊥ : Subgroup G) : Set G)
  have hn : N = ⊤ := normalizer_eq_top _
  let g : N →* G := N.subtype
  have hg : Function.Surjective g := by
    intro x
    exact ⟨⟨x, by rw [hn]; trivial⟩, rfl⟩
  exact QuotientGroup.liftEquiv _ hg (by ext; rfl)

theorem only_bot_of_coprime [Fact p.Prime] [Finite G] (hp : ¬ p ∣ Nat.card G) (Q : PSub p G) : Q.val = ⊥ := by
  by_contra hne
  have hd := Q.property.card_eq_or_dvd.resolve_left
    (Q.val.one_lt_card_iff_ne_bot.mpr hne).ne'
  exact hp (hd.trans Q.val.card_subgroup_dvd_card)

/-- No nonidentity normal p-subgroup. -/
def CoreFree (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥

end AWC
