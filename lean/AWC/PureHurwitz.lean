module

public import AWC.PureFibre

/-! # The marked inequality for purely inseparable covers -/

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


theorem pure_marked_le {K F : Type*} [Field K] [Field F] [Algebra K L] [Algebra F L]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}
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
    (Fintype.card I : ℤ) * finrank E L ≤ markedNu S (fibre C L (labels P)) +
      (2 * finrank S⟮(x:E)⟯ E + h)*finrank E L := by
  obtain ⟨Q,hQ,hr,ht⟩ := unique_lifts hL hi
  have hp' (i : I) : (Place.restrict S E (Q i)).degree = 1 := by rw [hr i,hp]
  have ho' (i : I) : 0 < (Place.restrict S E (Q i)).ord (localCoord (x:E) c i) := by
    rw [hr i]; exact ho i
  have hu := inseparable_genus hE hL he hl hg hx hsep hs hlabels hd hn Q hQ ho' hp'
  rw [pure_fibre hE hQ hp'] at hu
  rw [ht,markedNu]
  linarith only [hu]

end AWC.Curve
