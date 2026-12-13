module

public import AWC.MarkedDegree

/-!
# Selecting independent marks

Each unsuccessful adjoining step loses at least a factor p. A lower
bound on the joint degree therefore controls how many labels get lost.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField Polynomial
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

variable {p s h : ℕ} [hp : Fact p.Prime] [ExpChar K p]
  [FiniteDimensional K L] [IsPurelyInseparable K L]

omit [FiniteDimensional K L] in
theorem short_step (E : IntermediateField K L) (x : L)
    (h : finrank E E⟮x⟯ < p^s) :
    p * finrank E E⟮x⟯ ≤ p^s := by
  let _ := expChar_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨m,hm⟩ := IsPurelyInseparable.finrank_eq_pow E E⟮x⟯ p
  rw [hm,Nat.pow_lt_pow_iff_right hp.out.one_lt] at h
  rw [hm,← pow_succ']
  exact Nat.pow_le_pow_right hp.out.pos h

theorem greedy (u : I → L) (S : Finset I)
    (hu : ∀ i, ∃ c : K, algebraMap K L c = u i ^ (p^s)) :
    ∃ T ⊆ S, degree K u T = (p^s)^T.card ∧
      p^(S.card-T.card) * degree K u S ≤ (p^s)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,hT,ht,hb⟩ := ih
    have hq := (pow_pos hp.out.pos s).ne'
    have he := simple_step (layer K u S) hq (hu i)
    have hc := Finset.card_le_card hT
    by_cases hs : finrank (layer K u S) (layer K u S)⟮u i⟯ = p^s
    · have hf := le_antisymm (simple_step (layer K u T) hq (hu i))
        (hs.ge.trans (simple_anti (layer_mono hT u) (u i)))
      have hn : i ∉ T := fun h => hi (hT h)
      refine ⟨insert i T, Finset.insert_subset_insert i hT,?_,?_⟩
      · rw [degree_insert, ht, hf, Finset.card_insert_of_notMem hn,pow_succ]
      · rw [degree_insert,hs,Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hn,
          Nat.add_sub_add_right,pow_succ (p^s) S.card, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hb
    · have hr := short_step (layer K u S) (u i) (lt_of_le_of_ne he hs)
      refine ⟨T,hT.trans (Finset.subset_insert _ _),ht,?_⟩
      rw [degree_insert,Finset.card_insert_of_notMem hi,
        show S.card+1-T.card = S.card-T.card+1 by omega,
        pow_succ,pow_succ (p^s) S.card]
      exact (le_of_eq (mul_mul_mul_comm _ _ _ _)).trans (Nat.mul_le_mul hb hr)

theorem select (u : I → L) (S : Finset I)
    (hu : ∀ i, ∃ c : K, algebraMap K L c = u i ^ (p^s))
    (hd : (p^s)^S.card ≤ p^h * degree K u S) :
    ∃ T ⊆ S, degree K u T = (p^s)^T.card ∧ S.card-T.card ≤ h := by
  obtain ⟨T,hT,he,hb⟩ := greedy u S hu
  refine ⟨T,hT,he, (Nat.pow_le_pow_iff_right hp.out.one_lt).mp ?_⟩
  exact Nat.le_of_mul_le_mul_right (hb.trans hd) (Module.finrank_pos (R := K) (M := layer K u S))

end AWC.Curve
