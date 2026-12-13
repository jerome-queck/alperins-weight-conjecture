module

public import AWC.Normalizer

/-! Reduction modulo normal p-subgroups, and normal Sylow groups. -/

@[expose] public section

noncomputable section
namespace AWC
open Subgroup
universe u
variable {p : ℕ} [Fact p.Prime] {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
variable (k : Type u) [Field k] [CharP k p]

/-- The entire weight mass scales by the order of the kernel. -/
theorem mass_of_pKernel (f : G →* H) (hf : Function.Surjective f) (hker : IsPGroup p f.ker) :
    mass p k G = Nat.card f.ker * mass p k H := by
  let e : PSub p H → PSub p G := fun Q =>
    ⟨Q.val.comap f, Q.property.comap_of_ker_isPGroup f hker⟩
  have hinj : Function.Injective e := fun _ _ h =>
    Subtype.ext (comap_injective hf (congrArg Subtype.val h))
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (PSub p H)
  unfold mass
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective e hinj
  · intro Q hQ
    have hn : ¬ f.ker ≤ Q.val := fun h => hQ
      ⟨⟨Q.val.map f, Q.property.map f⟩, Subtype.ext (comap_map_eq_self h)⟩
    rw [local_z_zero k Q.property hker hn, mul_zero]
  · intro Q
    dsimp only [e]
    rw [card_normalizer_preimage f hf, z_congr k (localComapEquiv f hf _), Nat.mul_assoc]

/-- Both sides of the conjecture pass to, and lift from, a p-group extension. -/
theorem holds_iff_of_pKernel (f : G →* H) (hf : Function.Surjective f)
    (hker : IsPGroup p f.ker) : Holds p k G ↔ Holds p k H := by
  rw [Holds, Holds, mass_of_pKernel k f hf hker, card_source f hf, l_of_pKernel k f hf hker,
    Nat.mul_assoc, Nat.mul_right_inj (Nat.card_pos (α := f.ker)).ne']

theorem holds_quotient_iff (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    Holds p k G ↔ Holds p k (G ⧸ P) :=
  holds_iff_of_pKernel k (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
    (by rw [QuotientGroup.ker_mk']; exact hP)

/-- N_G(1)/1 is naturally G. -/
def localBotEquiv : Local (⊥ : Subgroup G) ≃* G := by
  let N := normalizer ((⊥ : Subgroup G) : Set G)
  have hn : N = ⊤ := normalizer_eq_top _
  let g : N →* G := N.subtype
  have hg : Function.Surjective g := by
    intro x
    exact ⟨⟨x, by rw [hn]; trivial⟩, rfl⟩
  exact QuotientGroup.liftEquiv _ hg (by ext; rfl)

theorem only_bot_of_coprime (hp : ¬ p ∣ Nat.card G) (Q : PSub p G) : Q.val = ⊥ := by
  by_contra hne
  have hd := Q.property.card_eq_or_dvd.resolve_left
    (Q.val.one_lt_card_iff_ne_bot.mpr hne).ne'
  exact hp (hd.trans Q.val.card_subgroup_dvd_card)

/-- Alperin's weight equality away from the group order. -/
theorem holds_of_coprime (hp : ¬ p ∣ Nat.card G) : Holds p k G := by
  classical
  let Q₀ : PSub p G := ⟨⊥, IsPGroup.of_bot⟩
  let _ := Fintype.ofFinite (PSub p G)
  unfold Holds mass
  rw [Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ _)]
  · dsimp only [Q₀]
    rw [z_congr k localBotEquiv, z_of_coprime k hp, normalizer_eq_top, card_top]
  · exact fun Q _ hn => (hn (Subtype.ext (only_bot_of_coprime hp Q))).elim

/-- All finite groups with a normal Sylow p-subgroup, over every field of characteristic p. -/
theorem holds_of_normal_sylow (P : Sylow p G) [P.Normal] : Holds p k G := by
  rw [holds_quotient_iff k _ P.isPGroup]
  apply holds_of_coprime k
  rw [← Subgroup.index_eq_card]
  exact P.not_dvd_index

theorem holds_of_pGroup (h : IsPGroup p G) : Holds p k G := by
  rw [holds_quotient_iff k ⊤ (h.to_subgroup ⊤)]
  apply holds_of_coprime k
  rw [← Subgroup.index_eq_card, Subgroup.index_top]
  exact (Fact.out : p.Prime).not_dvd_one

theorem holds_of_nilpotent [Group.IsNilpotent G] : Holds p k G := by
  let P : Sylow p G := Classical.arbitrary _
  have := Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent P
  exact holds_of_normal_sylow k P

/-- No nonidentity normal p-subgroup. -/
def CoreFree (p : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥

theorem reduce_to_coreFree
    (h : ∀ (H : Type u) [Group H] [Finite H], CoreFree p H → p ∣ Nat.card H → Holds p k H) :
    Holds p k G := by
  classical
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hd : p ∣ Nat.card G
    · by_cases hc : CoreFree p G
      · exact h G hc hd
      unfold CoreFree at hc
      push Not at hc
      obtain ⟨P, hnorm, hP, hne⟩ := hc
      apply (holds_quotient_iff k P hP).mpr
      have hlt : Nat.card (G ⧸ P) < n := by
        rw [← hn, P.card_eq_card_quotient_mul_card_subgroup]
        simpa using Nat.mul_lt_mul_of_pos_left (P.one_lt_card_iff_ne_bot.mpr hne)
          (Nat.card_pos (α := G ⧸ P))
      exact ih _ hlt rfl
    · exact holds_of_coprime k hd

end AWC
