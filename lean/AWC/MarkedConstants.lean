module

public import AWC.MarkedSpan

/-! # Constants for simultaneous expansion at independent marks -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField Submodule
variable {k K L S I J T : Type*} [Field k] [Field K] [Field L] [Field S]
  [Algebra k L] [Algebra K L] [Algebra k S] [Algebra S L] [IsScalarTower k S L]
  {Q : ℕ}


theorem basis_span [FiniteDimensional k S] (D : IntermediateField k S) (c : D) :
    algebraMap S L c.val ∈ span k (Set.range
      (fun t => algebraMap S L (Module.finBasis k D t).val)) := by
  let b := Module.finBasis k D
  let f := (IsScalarTower.toAlgHom k S L).comp D.val
  change f c ∈ span k (Set.range (fun t => f (b t)))
  rw [← b.sum_repr c,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

theorem partial_columns [Fintype I] [Nonempty I] [FiniteDimensional k S]
    (c : I → S) (u : I → L)
    (he : ∀ i j, u i = u j + algebraMap S L (c j - c i))
    (hq : Q ≠ 0) (hs : ∀ x : S, ∃ y : k, algebraMap k S y = x^Q) :
    ∃ (m : ℕ) (b : Fin m → S), 0 < m ∧ m*Q ≤ Q^Fintype.card I ∧
      (∀ i j, window k Q (algebraMap S L ∘ b) (u i) ≤ window k Q (algebraMap S L ∘ b) (u j)) ∧
      (∀ i, (1 : L) ∈ window k Q (algebraMap S L ∘ b) (u i)) := by
  classical
  let o : I := Classical.arbitrary I
  let D := layer k (fun i => c i - c o) (Finset.univ.erase o)
  let b := fun t => (Module.finBasis k D t).val
  have hc (i : I) : c i - c o ∈ D := by
    by_cases hi : i = o
    · rw [hi, sub_self]; exact D.zero_mem
    exact IntermediateField.subset_adjoin _ _ ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
  have hd (i j : I) : c j - c i ∈ D := by
    simpa only [sub_sub_sub_cancel_right] using D.sub_mem (hc j) (hc i)
  have hb (z : D) : algebraMap S L z.val ∈ span k (Set.range (algebraMap S L ∘ b)) :=
    basis_span D z
  refine ⟨_,b,Module.finrank_pos,?_,?_,?_⟩
  · have hm : finrank k D ≤ Q^(Finset.univ.erase o).card :=
      degree_bound hq _ _ (fun i => hs (c i - c o))
    refine (Nat.mul_le_mul_right _ hm).trans_eq ?_
    rw [← pow_succ,Finset.card_erase_add_one (Finset.mem_univ o),Finset.card_univ]
  · intro i j
    exact translated_le hb (fun t => ⟨Module.finBasis k D t,rfl⟩)
      (d := ⟨_,hd i j⟩) (he i j)
  · intro i
    simpa using constant_mem (x := u i) hb (Nat.pos_of_ne_zero hq) (1 : D)

end AWC.Curve
