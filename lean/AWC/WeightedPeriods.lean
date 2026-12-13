module

public import AWC.GenericOrbit
public import AWC.MarkDegree

/-! # The unconditional place-period estimate for the special elliptic curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (xCoord_some yCoord_some nonsingular_coords some_coords eq_of_coords
  eq_or_eq_neg_of_xCoord_eq some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L] [IsScalarTower κ T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]

open Module TauCeti
variable {S : Type} [Field S] [Algebra T S] [Algebra κ S] [IsScalarTower κ T S]
    [DecidableEq S] [FiniteDimensional T S] {σ : Gal(S/κ)}
    [W.IsElliptic] (H : Marking W T L Γ p n)

attribute [local instance 2000] Algebra.toSMul

abbrev fieldAlgebra (W : WeierstrassCurve κ) (S : Type) [Field S] [Algebra κ S] :
    Algebra κ (FF W S) := ((algebraMap S (FF W S)).comp (algebraMap κ S)).toAlgebra

omit [DecidableEq L] in
theorem Marking.all_periods [IsAlgClosed L] (hp : addOrderOf P = n) {j : ℕ}
    (hσ : Extends σ.toRingEquiv (H.δ^j).toRingEquiv)
    (V : Place S (FF W S)) (i : ℕ) (h : FixesPlace (shift σ (j • P)^i) V) :
    n ∣ (j * finrank T S) * (i * V.degree) := by
  let _ := fieldAlgebra W S
  let _ : IsScalarTower κ S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy := generic_shift σ (j • P)
  rw [map_nsmul] at hy
  exact H.period_bound hp (W⁄S).toAffine.isFunctionField hσ
    (ρ:=liftShift σ (j • P)) (shift_over _ _) _ hy V i h

end AWC.Ell
