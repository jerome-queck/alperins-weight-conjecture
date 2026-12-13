module

public import Block.Step

/-! # Weight mass as a sum over the next subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {E : k[G]} [Fintype (Subgroup G)] [Fact p.Prime] [CharP k p]

theorem mass_chain (he : Central E) (h : State p P H) :
    mass p (mark P H E) =
      ∑ Q : Subgroup G, if between p P H Q then chainTerm E Q (H ⊓ N Q) else 0 := by
  let _ := Fintype.ofFinite (PSub p H)
  let i (A : PSub p H) := A.val.map H.subtype
  have hinj : Injective i := fun _ _ heq => Subtype.ext (map_injective H.subtype_injective heq)
  unfold mass
  apply Fintype.sum_of_injective i hinj
  · intro Q hq
    exact ite_eq_right (fun ht => hq ⟨⟨Q.subgroupOf H,
      ht.2.2.of_equiv (subgroupOfEquivOfLe ht.2.1).symm⟩,map_subgroupOf_eq_of_le ht.2.1⟩)
  intro A
  have hi : (i A).subgroupOf H = A.val :=
    comap_map_eq_self_of_injective H.subtype_injective _
  by_cases ha : P ≤ i A
  · have hb : between p P H (i A) := ⟨ha,map_subtype_le _,A.property.map _⟩
    rw [ite_eq_left hb,← term_step he h hb,hi]
  have hn : ¬ P.subgroupOf H ≤ A.val := fun hl => ha
    ((map_subgroupOf_eq_of_le h.lower).symm.le.trans (map_mono hl))
  let _ := normal_subgroupOf_of_le_normalizer h.upper
  have hz := local_z_zero k A.property
    (h.group.of_equiv (subgroupOfEquivOfLe h.lower).symm) hn
  rw [ite_eq_right (fun hb => ha hb.1), term,projCount_zero _ hz,mul_zero]

def higher (R : Type*) [CommRing R] (E : k[G]) (P H : Subgroup G) : R :=
  if P = ⊥ then 0 else (chainTerm E P H : R)

def reducedL (R : Type*) [CommRing R] (E : k[G]) (P H : Subgroup G) : R :=
  (Lmass E P H : R) - (Nat.card H : R) * rootCorrection E P H

theorem chain_weight_sum (R : Type*) [CommRing R] (he : Central E) (h : State p P H) :
    chainSum p (higher R E) P H =
      (mass p (mark P H E) : R) - (Nat.card H : R) * rootCorrection E P H := by
  rw [mass_chain he h,Nat.cast_sum,eq_sub_iff_add_eq]
  have heq : (Nat.card H : R) * rootCorrection E P H =
      ∑ Q : Subgroup G, if Q = ⊥ then
        (if between p P H Q then (chainTerm E Q (H ⊓ N Q) : R) else 0) else 0 := by
    rw [Fintype.sum_ite_eq',N,normalizer_eq_top,inf_of_le_left le_top]
    by_cases ht : P = ⊥
    · subst P
      rw [ite_eq_left h.self,rootCorrection,ite_eq_left rfl,chainTerm,bot_subgroupOf,
        term_bot,Nat.cast_mul]
    rw [rootCorrection,ite_eq_right ht,Nat.cast_zero,mul_zero,
      ite_eq_right (show ¬ between p P H ⊥ from fun q => ht (le_bot_iff.mp q.1))]
  rw [heq,chainSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  unfold higher
  by_cases hb : between p P H Q
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
    by_cases hq : Q = ⊥
    · rw [ite_eq_left hq, ite_eq_left hq,zero_add]
    rw [ite_eq_right hq, ite_eq_right hq,add_zero]
  rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb,Nat.cast_zero,ite_self,zero_add]

theorem mass_of_cancel (R : Type*) [CommRing R] (he : Central E)
    (h : Cancels p (reducedL R E))
    (ih : ∀ P H : Subgroup G, State p P H → P ≠ ⊥ → Holds p (mark P H E)) :
    (Nat.card (⊤ : Subgroup G) : R) * simpleCount (mark ⊥ ⊤ E) =
      (mass p (mark ⊥ ⊤ E) : R) := by
  have hh (P H : Subgroup G) (hs : State p P H) (hp : P ≠ ⊥) :
      reducedL R E P H = chainSum p (higher R E) P H := by
    rw [chain_weight_sum R he hs,← ih P H hs hp,reducedL,Lmass]
  have hh' := h.root (higher R E) (by simp [higher]) hh
  rw [chain_weight_sum R he root_state,reducedL,Lmass,Nat.cast_mul,sub_left_inj] at hh'
  exact hh'

end AWC.Block
