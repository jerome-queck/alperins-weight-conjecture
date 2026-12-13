module

public import AWC.ScaleHurwitz

/-! # Passing the marked inequality up a tower -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]


variable {D Y : Type*} [Field D] [Field Y]
  [Algebra C D] [Algebra S D] [IsScalarTower S C D]
  [Algebra L Y] [Algebra E Y] [IsScalarTower E L Y]
  [Algebra D Y] [Algebra C Y] [Algebra S Y]
  [IsScalarTower C D Y] [IsScalarTower C L Y]
  [IsScalarTower S D Y] [IsScalarTower S E Y]
  [FiniteDimensional L Y] [FiniteDimensional E Y]


omit [IsScalarTower S C D] in
theorem fibre_tower (A : Finset (Place S E)) :
    fibre D Y (fibre C L A) = fibre D Y A := by
  ext Q
  rw [mem_fibre,mem_fibre,mem_fibre,Place.restrict_restrict]

include C L in
theorem propagate [FiniteDimensional C D] [Algebra.IsSeparable L Y]
    (hL : IsFunctionField C L) (hY : IsFunctionField D Y) (hl : IsIntegrallyClosedIn C L)
    (hy : IsIntegrallyClosedIn D Y) (A : Finset (Place S E)) {n err : ℤ}
    (hu : n*finrank E L ≤ markedNu S (fibre C L A) + err*finrank E L) :
    n*finrank E Y ≤ markedNu S (fibre D Y A) + err*finrank E Y := by
  have hb := marked_le_scaled (R := S) hL hY hl hy (fibre C L A)
  rw [fibre_tower] at hb
  have h := mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg (finrank L Y))
  rw [← finrank_mul_finrank E L Y,Nat.cast_mul]
  linarith only [hb,h]

end AWC.Curve
