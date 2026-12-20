-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Weights
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow

/-! # A stabilizing p-group with controlled index and a cyclic image -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup MulAction
variable {G J Λ Θ X : Type*} [Group G] [Group J] [Group Λ] [Group Θ]
    {p b j : ℕ}

theorem orbit_index [Finite X] [MulAction Λ X]
    (hd : ¬ p^b ∣ Nat.card X) : ∃ x : X, ¬ p^b ∣ (stabilizer Λ x).index := by
  classical
  by_contra! he
  apply hd
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (orbitRel.Quotient Λ X)
  have ht := orbit_sum (G:=Λ) (fun _ : X => 1) (fun _ _ => rfl)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at ht
  rw [Nat.card_eq_fintype_card,ht]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Nat.card_congr (orbitEquivQuotientStabilizer Λ _),← index_eq_card]
  exact he _

theorem small_stabilizer (Λ : Type*) [Group Λ] [Finite Λ] [Finite X]
    [MulAction Λ X] [hp : Fact p.Prime] (hd : ¬ p^b ∣ Nat.card X) :
    ∃ (x : X) (H : Subgroup Λ), IsPGroup p H ∧ H ≤ stabilizer Λ x ∧ ¬ p^b ∣ H.index := by
  obtain ⟨x,hx⟩ := orbit_index (Λ:=Λ) hd
  let T := stabilizer Λ x
  let P : Sylow p T := Classical.arbitrary _
  refine ⟨x,P.map T.subtype,P.isPGroup.map _,?_,?_⟩
  · rintro _ ⟨g,_,rfl⟩
    exact g.property
  rw [index_map_subtype]
  exact fun h => hx ((hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left b |>.dvd_of_dvd_mul_left h)

theorem finite_middle [Finite J] [Finite Θ] {ι : J →* Λ} {π : Λ →* Θ}
    (hk : ι.range = π.ker) : Finite Λ := by
  have hf : Finite π.ker := hk ▸ (Finite.of_surjective _ ι.rangeRestrict_surjective : Finite ι.range)
  exact Nat.finite_of_card_ne_zero (by
    rw [← card_ker_mul_card_range π]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')

theorem index_formula [Finite Λ] [Finite Θ] {ι : J →* Λ} {π : Λ →* Θ}
    (hk : ι.range = π.ker) (ho : Surjective π) (H : Subgroup Λ) :
    H.index = (H.map π).index * (H.comap ι).index := by
  rw [index_comap,hk]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=H))
  rw [index_mul_card,← card_ker_mul_card_of_surjective ho]
  have ht := relIndex_mul_card π.ker H
  rw [relIndex_ker,inf_comm] at ht
  conv_rhs => rw [← ht]
  rw [mul_mul_mul_comm,index_mul_card,relIndex_mul_card,mul_comm]

theorem small_image [Finite Λ] [Finite Θ] [IsCyclic Θ] {ι : J →* Λ} {π : Λ →* Θ}
    (hk : ι.range = π.ker) (ho : Surjective π) (x : Θ) {H : Subgroup Λ}
    (h : ¬ p^b ∣ H.index) :
    ∃ (j : ℕ) (g : Λ), g ∈ H ∧ π g = x^j ∧ ¬ p^b ∣ j*(H.comap ι).index := by
  let _ : CommGroup Θ := IsCyclic.commGroup
  obtain ⟨g,hg,he⟩ := mem_map.mp ((H.map π).pow_index_mem x)
  exact ⟨_,g,hg,he,by rwa [← index_formula hk ho]⟩

end AWC.Arithmetic
