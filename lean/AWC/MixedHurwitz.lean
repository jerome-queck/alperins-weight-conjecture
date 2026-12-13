module

public import AWC.FibreTower

/-!
# The lower bound for a residue field

Only the degree of the reduced inverse image is used. No constancy of
the indices over a marked place is required in this estimate.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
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
