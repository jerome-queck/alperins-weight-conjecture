-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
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

section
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

end

/-! ## Passing the marked inequality up a tower -/

section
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

end

/-!
## The lower bound for a residue field

Only the degree of the reduced inverse image is used. No constancy of
the indices over a marked place is required in this estimate.
-/

variable {I : Type*} [FiniteDimensional S C] [FiniteDimensional E L]
    {x : Eˣ} {c : I → S}

open IntermediateField
variable [Fintype I] {p s : ℕ} [Fact p.Prime] [ExpChar S p] [ExpChar L p]
    [IsPurelyInseparable E L]

variable {D Y : Type*} [Field D] [Field Y]
  [Algebra C D] [Algebra S D] [IsScalarTower S C D]
  [Algebra L Y] [Algebra E Y] [IsScalarTower E L Y]
  [Algebra D Y] [Algebra C Y] [Algebra S Y]
  [IsScalarTower C D Y] [IsScalarTower C L Y]
  [IsScalarTower S D Y] [IsScalarTower S E Y]
  [FiniteDimensional L Y] [FiniteDimensional E Y]

variable [FiniteDimensional C D] [Algebra.IsSeparable L Y]

theorem mixed_hurwitz {K F : Type*} [Field K] [Field F] [Algebra K L] [Algebra F L]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}
    (hY : IsFunctionField D Y) (hy : IsIntegrallyClosedIn D Y)
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hsep : ∀ y : E, IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y))
    (hs : ∀ a, powerDegree S p a = (p^a)^Fintype.card I)
    (hlabels : ∀ y : F, IsSeparable (markedField K (algebraMap E L x) c) (algebraMap F L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank F L → j ≤ h) (hn : h < Fintype.card I)
    (P : I → Place S E) (hi : Function.Injective P)
    (ho : ∀ i, 0 < (P i).ord (localCoord (x:E) c i))
    (hp : ∀ i, (P i).degree = 1) :
    (Fintype.card I : ℤ) * finrank E Y ≤ markedNu S (fibre D Y (labels P)) +
      (2 * finrank S⟮(x:E)⟯ E + h)*finrank E Y :=
  propagate hL hY hl hy _ (pure_marked_le hE hL he hl hg hx hsep hs hlabels hd hn P hi ho hp)

end AWC.Curve
