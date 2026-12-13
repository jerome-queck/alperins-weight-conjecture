module

public import AWC.ReducedFibre

/-! # Bounds on the different, with the equality case -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]
variable [Algebra.IsSeparable E L]


theorem different_bound (hE : IsFunctionField S E) (A : Finset (Place S E)) :
    Divisor.conorm C L (ofFinset A) ≤ Divisor.different C L hE + ofFinset (fibre C L A) := by
  classical
  intro Q
  change (Divisor.conorm C L (ofFinset A)).coeff Q ≤
    (Divisor.different C L hE + ofFinset (fibre C L A)).coeff Q
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre]
  by_cases h : Place.restrict S E Q ∈ A
  · simp only [ite_eq_left h,mul_one]
    exact Divisor.ramificationIdx_le_coeff_different_add_one C L hE Q
  · simp only [ite_eq_right h,mul_zero,add_zero]
    exact coeff_nonneg (Divisor.different_nonneg C L hE) Q

theorem different_charZero [CharZero S] (hE : IsFunctionField S E) (A : Finset (Place S E))
    (ha : ∀ Q : Place C L, Place.restrict S E Q ∉ A → Place.ramificationIdx E Q = 1) :
    Divisor.conorm C L (ofFinset A) = Divisor.different C L hE + ofFinset (fibre C L A) := by
  classical
  apply WeilDivisor.ext
  intro Q
  have he := (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hE Q).mpr
    (Place.isTame_of_charZero S E Q)
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre]
  by_cases h : Place.restrict S E Q ∈ A
  · rw [ite_eq_left h,mul_one,he]
  · rw [ite_eq_right h,mul_zero,add_zero]
    rw [ha _ h,Nat.cast_one] at he
    omega

theorem tame_of_equal (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (A : Finset (Place S E))
    (hd : Divisor.degree (Divisor.conorm C L (ofFinset A)) =
      Divisor.degree (Divisor.different C L hE + ofFinset (fibre C L A))) (Q : Place C L)
    (hq : Place.restrict S E Q ∈ A) : Place.IsTame S E Q := by
  classical
  have he := congrArg (fun D => WeilDivisor.coeff D Q)
    (degree_eq_of_le hL (different_bound (C := C) (L := L) hE A) hd)
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre,ite_eq_left hq,
    mul_one] at he
  exact (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hE Q).mp he.symm

theorem tame_prime {p : ℕ} [CharP S p] {Q : Place C L} (h : Place.IsTame S E Q) :
    ¬ p ∣ Place.ramificationIdx E Q := by
  intro hp
  apply ((Place.isTame_iff S E Q).mp h).2
  change (Place.ramificationIdx E Q : (Place.restrict S E Q).ResidueField) = 0
  let _ := charP_of_injective_algebraMap
    (algebraMap S (Place.restrict S E Q).ResidueField).injective p
  exact (CharP.cast_eq_zero_iff _ p _).mpr hp

end AWC.Curve
