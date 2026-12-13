module

public import AWC.MarkedHurwitz

/-! # Degrees of the reduced fibres in the purely inseparable step -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]

variable {I : Type*} [Fintype I] [IsPurelyInseparable E L] [FiniteDimensional S C]

theorem unique_lifts (hL : IsFunctionField C L) {P : I → Place S E}
    (hi : Function.Injective P) :
    ∃ Q : I → Place C L, Function.Injective Q ∧ (∀ i, Place.restrict S E (Q i) = P i) ∧
      fibre C L (labels P) = labels Q := by
  have hb := Place.restrict_bijective_of_isPurelyInseparable S E hL
  choose Q hQ using fun i => hb.surjective (P i)
  refine ⟨Q,?_,hQ,?_⟩
  · intro i j he
    apply hi
    rw [← hQ i,← hQ j,he]
  · ext R
    rw [mem_fibre,mem_labels,mem_labels]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,hb.injective ((hQ i).trans hi)⟩,
      fun ⟨i,hi⟩ => ⟨i,(hQ i).symm.trans (congrArg (fun R : Place C L => Place.restrict S E R) hi)⟩⟩

omit [IsPurelyInseparable E L] [FiniteDimensional S C] [Algebra S L] [IsScalarTower S C L] in
theorem labels_sum {P : I → Place C L} (hi : Function.Injective P) :
    reducedDegree S (labels P) = ∑ i, ((Marks.f S (P i) : ℕ) : ℤ) := by
  classical
  rw [reducedDegree_sum,labels,Finset.sum_image hi.injOn]

theorem pure_fibre {Q : I → Place C L} (hE : IsFunctionField S E)
    (hi : Function.Injective Q) (hp : ∀ i, (Place.restrict S E (Q i)).degree = 1) :
    (∑ i, ((finrank E L - Marks.f S (Q i) : ℕ) : ℤ)) =
      (Fintype.card I : ℤ) * finrank E L - reducedDegree S (labels Q) := by
  have hh (i : I) : Marks.f S (Q i) ≤ finrank E L := by
    rw [← above_ef hE (Q i) (hp i)]
    exact Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos _ _)
  rw [labels_sum hi]
  simp only [Nat.cast_sub (hh _),Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

end AWC.Curve
