module

public import AWC.LiftMarks

/-! # Purely inseparable genus estimate at independent marks -/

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
variable [Fintype I] {p s : ℕ} [ExpChar S p] [ExpChar L p]
    [IsPurelyInseparable E L]


theorem independent_bound [Nonempty I]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hsep : ∀ y : E, IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y))
    (hq : finrank E L = p^s) [FiniteDimensional (iterateFrobenius S p s).fieldRange S]
    (P : I → Place C L) (hi : Function.Injective P)
    (ho : ∀ i, 0 < (Place.restrict S E (P i)).ord (localCoord (x:E) c i))
    (hp : ∀ i, (Place.restrict S E (P i)).degree = 1)
    (hd : finrank (iterateFrobenius L p s).fieldRange (shifts p s (algebraMap E L x) c) =
      (p^s)^Fintype.card I) :
    (∑ i, ((finrank E L - Marks.f S (P i) : ℕ) : ℤ)) ≤
      nu S C L + 2 * finrank S⟮(x:E)⟯ E * finrank E L := by
  have hf : IsFunctionField S L := hE.finite_extension
  obtain ⟨m,n,⟨A⟩,hne,ha⟩ := coordinates (p := p) (s := s) hf _ c hsep hd
  let _ := hE.finiteDimensional_adjoin hx
  let M := above x c P hi ho
  have hdeg (i : I) : M.r i * Marks.f S (M.P i) = finrank E L := above_ef hE _ (hp i)
  exact M.bound A hE hL he hl hg hq hdeg ha finrank_pos (Divisor.degree_poles hE x hx)

end AWC.Curve
