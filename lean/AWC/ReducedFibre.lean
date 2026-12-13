module

public import AWC.InseparableGenus
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-! # The reduced inverse image of a set of places -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]


def fibre (C L : Type*) [Field C] [Field L] [Algebra S C] [Algebra C L]
    [Algebra S L] [Algebra E L] [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] (A : Finset (Place S E)) : Finset (Place C L) :=
  (Divisor.conorm C L (ofFinset A)).support

theorem mem_fibre {A : Finset (Place S E)} {Q : Place C L} :
    Q ∈ fibre C L A ↔ Place.restrict S E Q ∈ A := by
  rw [fibre,Divisor.mem_support_conorm_iff C L,support_ofFinset]

def reducedDegree (S : Type*) [Field S] [Algebra S C] (A : Finset (Place C L)) : ℤ :=
  finrank S C * Divisor.degree (ofFinset A)

omit [Algebra S L] [IsScalarTower S C L] in
theorem reducedDegree_sum (A : Finset (Place C L)) :
    reducedDegree S A = ∑ P ∈ A, ((Marks.f S P : ℕ) : ℤ) := by
  rw [reducedDegree,ofFinset_eq_sum,map_sum,Finset.mul_sum]
  simp only [Marks.f,Nat.cast_mul,Divisor.degree_ofPoint]

theorem reducedDegree_self (A : Finset (Place S E)) :
    reducedDegree S A = Divisor.degree (ofFinset A) := by
  rw [reducedDegree,Module.finrank_self,Nat.cast_one,one_mul]

def labels {I : Type*} [Fintype I] (P : I → Place S E) : Finset (Place S E) := by
  classical
  exact Finset.univ.image P

theorem mem_labels {I : Type*} [Fintype I] {P : I → Place S E} {Q : Place S E} :
    Q ∈ labels P ↔ ∃ i, P i = Q := by
  classical
  simp [labels]

theorem labels_degree {I : Type*} [Fintype I] {P : I → Place S E} (hi : Function.Injective P)
    (hp : ∀ i, (P i).degree = 1) : Divisor.degree (ofFinset (labels P)) = Fintype.card I := by
  classical
  rw [ofFinset_eq_sum,map_sum,labels,Finset.sum_image hi.injOn]
  simp [hp]

theorem degree_eq_of_le {A B : Divisor C L} (hL : IsFunctionField C L)
    (hle : A ≤ B) (he : Divisor.degree A = Divisor.degree B) : A = B := by
  have h := (Divisor.degree_eq_zero_iff hL (sub_nonneg.mpr hle)).mp (by rw [map_sub,he,sub_self])
  exact (sub_eq_zero.mp h).symm

end AWC.Curve
