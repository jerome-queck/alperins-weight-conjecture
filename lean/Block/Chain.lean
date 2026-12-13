module

public import Block.Uniform
public import Block.Clamp

/-! # Cancelling chains normalized by a subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function
open scoped Classical
universe u
open Subgroup
variable {G : Type u} [Group G] {p : ℕ} {P Q H J D : Subgroup G}
    {R : Type*} [AddCommGroup R]

def between (p : ℕ) (P H Q : Subgroup G) : Prop := P ≤ Q ∧ Q ≤ H ∧ IsPGroup p Q

theorem State.next (h : State p P H) (q : between p P H Q) : State p Q (H ⊓ N Q) :=
  ⟨q.2.2,le_inf q.2.1 le_normalizer,le_inf ((centralizer_le q.1).trans h.cent)
    (centralizer_le_normalizer _),inf_le_right⟩

theorem State.self (h : State p P H) : between p P H P := ⟨le_rfl,h.lower,h.group⟩

def eligible (p : ℕ) (J H Q : Subgroup G) : Prop :=
  IsPGroup p Q ∧ Q ≤ H ∧ J ≤ N Q

variable [hp : Fact p.Prime] [Finite G]

theorem larger_normalizer (hQ : IsPGroup p Q) (h : P < Q) : P < Q ⊓ N P := by
  let _ := hQ.isNilpotent
  have ht : P.subgroupOf Q < ⊤ :=
    lt_top_iff_ne_top.mpr (mt subgroupOf_eq_top.mp h.not_ge)
  have ha := Group.normalizerCondition_of_isNilpotent _ ht
  rw [← subgroupOf_normalizer_eq h.le] at ha
  refine lt_of_le_not_ge (le_inf h.le le_normalizer) ?_
  intro hn
  exact ha.not_ge (fun x hx => hn ⟨x.property,hx⟩)

variable [Fintype (Subgroup G)]

abbrev delta (p : ℕ) (J : Subgroup G) (w : Subgroup G → R) (P H : Subgroup G) :=
  difference (eligible p J H) w P

theorem delta_restrict (w : Subgroup G → R) (hn : J ≤ N P) (H : Subgroup G) :
    delta p J w P H = delta p J w P (H ⊓ N P) := by
  have he : eligible p J (H ⊓ N P) = fun Q => eligible p J H Q ∧ Q ≤ N P := by
    ext Q
    simp only [eligible,le_inf_iff]
    tauto
  unfold delta
  rw [he]
  refine difference_restrict _ _ _ _ le_normalizer ?_ ?_
  · intro Q _ h
    exact ⟨h.1.to_le inf_le_left,inf_le_left.trans h.2.1,
      (le_inf h.2.2 (hn.trans le_normalizer)).trans inf_normalizer_le_normalizer_inf⟩
  · exact fun _ h hQ => larger_normalizer hQ.1 h

omit [Finite G] hp in
theorem delta_bot (w : Subgroup G → R) (hD : IsPGroup p D)
    (hd : D ≠ ⊥) (hj : D ≤ J) (hn : J ≤ N D)
    (hw : ∀ Q, J ≤ N Q → w Q = w (Q ⊔ D)) : delta p J w ⊥ ⊤ = 0 := by
  refine difference_vanish _ _ D ?_ (fun Q h => hw Q h.2.2) _ (mt le_bot_iff.mp hd)
  intro Q h
  exact ⟨h.1.to_sup_of_normal_left' hD (hj.trans h.2.2),le_top,
    (le_inf h.2.2 hn).trans (inf_normalizer_le_normalizer_sup _ _)⟩

def chainSum (p : ℕ) (d : Subgroup G → Subgroup G → R) (P H : Subgroup G) : R :=
  ∑ Q : Subgroup G, if between p P H Q then d Q (H ⊓ N Q) else 0

def Cancels (p : ℕ) (f : Subgroup G → Subgroup G → R) : Prop :=
  ∃ d : Subgroup G → Subgroup G → R, d ⊥ ⊤ = 0 ∧
    ∀ P H, State p P H → f P H = chainSum p d P H

theorem chain_single (w : Subgroup G → R) (J : Subgroup G) (h : State p P H) :
    (if J ≤ H then w P else 0) =
      chainSum p (fun Q K => if J ≤ K then delta p J w Q K else 0) P H := by
  simp only [chainSum]
  by_cases hj : J ≤ H
  · have he : eligible p J H P := ⟨h.group,h.lower,hj.trans h.upper⟩
    rw [ite_eq_left hj,← upper_difference w he,upper]
    refine Finset.sum_congr rfl fun Q _ => ?_
    by_cases hq : between p P H Q ∧ J ≤ H ⊓ N Q
    · rw [ite_eq_left hq.1.1,ite_eq_left hq.1,ite_eq_left hq.2]
      exact delta_restrict w (hq.2.trans inf_le_right) H
    rw [← ite_and,ite_eq_right hq]
    split
    · next hle =>
      exact difference_zero w fun ha => hq ⟨⟨hle,ha.2.1,ha.1⟩,le_inf hj ha.2.2⟩
    rfl
  rw [ite_eq_right hj]
  symm
  apply Finset.sum_eq_zero
  intro Q _
  rw [ite_eq_right (show ¬ J ≤ H ⊓ N Q from fun ht => hj (ht.trans inf_le_left)),ite_self]

theorem cancel_single (w : Subgroup G → R) (hD : IsPGroup p D)
    (hd : D ≠ ⊥) (hj : D ≤ J) (hn : J ≤ N D)
    (hw : ∀ Q, J ≤ N Q → w Q = w (Q ⊔ D)) :
    Cancels p (fun P H => if J ≤ H then w P else 0) := by
  refine ⟨fun Q K => if J ≤ K then delta p J w Q K else 0,?_,fun _ _ h => chain_single w J h⟩
  change (if J ≤ ⊤ then delta p J w ⊥ ⊤ else 0) = 0
  rw [ite_eq_left le_top,delta_bot w hD hd hj hn hw]

end AWC.Block
