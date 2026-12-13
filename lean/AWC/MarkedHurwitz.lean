module

public import AWC.MarkedDifferent

/-! # Hurwitz with a reduced marked divisor -/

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
variable [FiniteDimensional S C] [Algebra.IsSeparable S C]


def markedNu (S : Type*) [Field S] [Algebra S C] (A : Finset (Place C L)) : ℤ :=
  nu S C L + reducedDegree S A

theorem marked_hurwitz (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E)) :
    markedNu S (fibre C L A) - finrank E L * markedNu S A =
      (finrank S C : ℤ) * (Divisor.degree (Divisor.different C L hE + ofFinset (fibre C L A)) -
        Divisor.degree (Divisor.conorm C L (ofFinset A))) := by
  rw [markedNu,markedNu,reducedDegree_self,nu,nu,reducedDegree,Module.finrank_self,Nat.cast_one,
    one_mul,hurwitz_genus_formula hE hL he hl,Divisor.degree_add,mul_sub (finrank S C : ℤ),
    Divisor.finrank_mul_degree_conorm C L hE]
  ring

theorem marked_le (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E)) :
    (finrank E L : ℤ) * markedNu S A ≤ markedNu S (fibre C L A) := by
  rw [← sub_nonneg,marked_hurwitz hE hL he hl]
  exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr
    (Divisor.degree_le_of_le (different_bound hE A)))

theorem marked_charZero [CharZero S] (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E))
    (ha : ∀ Q : Place C L, Place.restrict S E Q ∉ A → Place.ramificationIdx E Q = 1) :
    markedNu S (fibre C L A) = (finrank E L : ℤ) * markedNu S A := by
  rw [← sub_eq_zero,marked_hurwitz hE hL he hl,different_charZero hE A ha,sub_self,mul_zero]

theorem marked_tame (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E))
    (hu : markedNu S (fibre C L A) = (finrank E L : ℤ) * markedNu S A)
    (Q : Place C L) (hq : Place.restrict S E Q ∈ A) : Place.IsTame S E Q := by
  have hm := marked_hurwitz hE hL he hl A
  rw [hu,sub_self] at hm
  have h₀ : (finrank S C : ℤ) ≠ 0 := by exact_mod_cast (finrank_pos (R := S) (M := C)).ne'
  exact tame_of_equal hE hL A (sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_left h₀)).symm Q hq

end AWC.Curve
