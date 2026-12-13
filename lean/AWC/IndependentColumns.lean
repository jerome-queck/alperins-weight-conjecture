module

public import AWC.ColumnRank
public import AWC.SelectMarks

/-! # Simultaneous independent columns for the pole count -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField Submodule
variable {k K L S I J T : Type*} [Field k] [Field K] [Field L] [Field S]
  [Algebra k L] [Algebra K L] [Algebra k S] [Algebra S L] [IsScalarTower k S L]
  {Q : ℕ}

variable [FiniteDimensional K L]

def compositum (S K : Type*) [Field S] [Field K] [Algebra S L] [Algebra K L]
    (u : I → L) :=
  IntermediateField.adjoin (IntermediateField.adjoin K (Set.range u)) (Set.range (algebraMap S L))

theorem independent_columns [Algebra k K] [IsScalarTower k K L] [Fintype I]
    [Nonempty I] [FiniteDimensional k S] (c : I → S) (u : I → L)
    (he : ∀ i j, u i = u j + algebraMap S L (c j - c i))
    (hq : Q ≠ 0) (hs : ∀ x : S, ∃ y : k, algebraMap k S y = x^Q)
    (hu : ∀ i, ∃ z : K, algebraMap K L z = (u i)^Q)
    (hd : finrank K (IntermediateField.adjoin K (Set.range u)) = Q^Fintype.card I) :
    ∃ (m n : ℕ) (b : Fin m × Fin n → S),
      (∀ i, LinearIndependent K (col Q (algebraMap S L ∘ b) (u i))) ∧
      (∀ i j, window k Q (algebraMap S L ∘ b) (u i) ≤ window k Q (algebraMap S L ∘ b) (u j)) ∧
      Fintype.card (Fin m × Fin n) * Q = finrank K (compositum S K u) := by
  let H := IntermediateField.adjoin K (Set.range u)
  obtain ⟨n,b,_,hb,h,h₁⟩ := partial_columns c u he hq hs
  obtain ⟨m,e,hm,he'⟩ := constant_basis S H L
  let a := algebraMap S L ∘ e
  let v := algebraMap S L ∘ b
  have ha : Fintype.card (Fin m) = finrank H (span H (Set.range a)) := by
    rw [Fintype.card_fin,show span H (Set.range a) = _ from he']; exact hm
  have hv : Fintype.card (Fin n)*Q ≤ finrank K H :=
    (by rw [Fintype.card_fin]; exact hb.trans_eq hd.symm)
  have hr (i : I) := column_rank (b := v) (x := u i) H
    (fun _ hz => marked_span hu h h₁ i hz) hv ha
  refine ⟨m,n,fun t => e t.1 * b t.2,?_⟩
  rw [show algebraMap S L ∘ (fun t : Fin m × Fin n => e t.1 * b t.2) = combine a v from
    funext (fun t => map_mul _ _ _)]
  refine ⟨fun i => (hr i).1,fun i j => combine_le (h i j),?_⟩
  rw [(hr (Classical.arbitrary I)).2,show span H (Set.range a) = _ from he',
    span_dim,finrank_mul_finrank]
  rfl

end AWC.Curve
