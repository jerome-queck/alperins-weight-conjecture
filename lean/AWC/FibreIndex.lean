module

public import AWC.EulerGap

/-! # Recovering a Galois ramification index from a reduced fibre degree -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]


theorem ramification_const [IsGalois E L] {P Q : Place C L}
    (h : Place.restrict S E P = Place.restrict S E Q) :
    Place.ramificationIdx E P = Place.ramificationIdx E Q := by
  have hm (R : Place C L) :
      Place.ramificationIdx E R = Place.ramificationIdx E (Place.restrict S L R) := by
    rw [Place.ramificationIdx_restrict_mul (k₁ := S) (F₁ := L),Place.ramificationIdx_self,one_mul]
  rw [hm P,hm Q]
  apply Place.ramificationIdx_eq_of_restrict_eq
  rw [Place.restrict_restrict,Place.restrict_restrict,h]

theorem conorm_fibre [IsGalois E L] {P : Place S E} {Q : Place C L}
    (h : Place.restrict S E Q = P) :
    Divisor.conorm C L (ofFinset {P}) = Place.ramificationIdx E Q •
      ofFinset (fibre C L {P}) := by
  classical
  apply WeilDivisor.ext
  intro R
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_nsmul,mem_fibre,
    Finset.mem_singleton]
  by_cases he : Place.restrict S E R = P
  · rw [ramification_const (he.trans h.symm)]
  · simp [he]

theorem index_mul_degree [FiniteDimensional S C] [IsGalois E L] (hE : IsFunctionField S E)
    {P : Place S E} {Q : Place C L} (hp : P.degree = 1) (h : Place.restrict S E Q = P) :
    (Place.ramificationIdx E Q : ℤ) * reducedDegree S (fibre C L {P}) = finrank E L := by
  have hh := Divisor.finrank_mul_degree_conorm C L hE (ofFinset {P})
  rw [conorm_fibre h,degree_scale] at hh
  have he : Divisor.degree (ofFinset {P}) = 1 := by
    rw [ofFinset_eq_sum,Finset.sum_singleton,Divisor.degree_ofPoint,hp,Nat.cast_one]
  rw [he,mul_one,mul_left_comm] at hh
  exact hh

def unmark (A : Finset (Place S E)) (P : Place S E) : Finset (Place S E) := by
  classical
  exact A.erase P

theorem split_fibre {P : Place S E} {A : Finset (Place S E)} (hp : P ∈ A) :
    reducedDegree S (fibre C L A) =
    reducedDegree S (fibre C L {P}) + reducedDegree S (fibre C L (unmark A P)) := by
  classical
  have h : ofFinset (fibre C L A) = ofFinset (fibre C L {P}) +
      ofFinset (fibre C L (unmark A P)) := by
    apply WeilDivisor.ext
    intro R
    simp only [coeff_add,coeff_ofFinset,mem_fibre,unmark,Finset.mem_erase,Finset.mem_singleton]
    by_cases he : Place.restrict S E R = P
    · simp [he,hp]
    · simp [he]
  rw [reducedDegree,h,Divisor.degree_add,mul_add]
  rfl

end AWC.Curve
