module

public import AWC.PureHurwitz
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-! # Separable ramification estimates with dimensions over a fixed ground field -/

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

variable [FiniteDimensional S C]

omit [FiniteDimensional E L] in
include L in
theorem constant_separable (he : IsIntegrallyClosedIn S E) :
    Algebra.IsSeparable S C := by
  let f := IsScalarTower.toAlgHom S C L
  refine ⟨fun x => ?_⟩
  have hx := (Algebra.IsIntegral.isIntegral (R := S) x).map f
  change (minpoly S x).Separable
  rw [← minpoly.algHom_eq f f.injective x,← Polynomial.separable_map (algebraMap S E),
    TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn he hx]
  exact Algebra.IsSeparable.isSeparable E (f x)

omit [FiniteDimensional E L] [Algebra.IsSeparable E L] [FiniteDimensional S C]
  [Algebra S L] [IsScalarTower S C L] in
theorem marked_scale {R : Type*} [Field R] [Algebra R S] [Algebra R C] [IsScalarTower R S C]
    (A : Finset (Place C L)) :
    markedNu R A = (finrank R S : ℤ)*markedNu S A := by
  unfold markedNu nu reducedDegree
  rw [← finrank_mul_finrank R S C,Nat.cast_mul]
  ring

theorem marked_le_scaled {R : Type*} [Field R] [Algebra R S] [Algebra R C] [IsScalarTower R S C]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E)) :
    (finrank E L : ℤ) * markedNu R A ≤ markedNu R (fibre C L A) := by
  let _ := constant_separable (C := C) (L := L) he
  have h := marked_le hE hL he hl A
  rw [marked_scale (S := S), marked_scale (S := S) (fibre C L A), mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

end AWC.Curve
