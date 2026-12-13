module

public import AWC.SectionGrowth

/-! # Section comparisons along an orbit of prolongations -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K B] [Algebra K Y] [Algebra B Y]
    [IsScalarTower K B Y] [FiniteDimensional B Y]
    [Field S] [Field E] [Field C] [Field L]
    [Algebra S E] [Algebra S C] [Algebra C L] [Algebra S L] [Algebra E L]
    [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] [FiniteDimensional S C]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}

open Filter

def Carries (r : Reduction u E) (D : Divisor K B) (d : Divisor S E)
    (A : Finset (Place K B)) (a : Finset (Place S E)) : Prop :=
  ∀ᶠ n : ℕ in atTop, BaseFits r (n • D) (n • d) A a

structure Specialization (P : Places v w S (fun _ => L)) (r : Reduction u E)
    (C : Type*) [Field C] [Algebra C L] (D : Divisor K B) (d : Divisor S E) : Prop where
  compat : Compatible P r
  hB : IsFunctionField K B
  hY : IsFunctionField K Y
  hE : IsFunctionField S E
  hL : IsFunctionField C L
  hy : IsIntegrallyClosedIn K Y
  hl : IsIntegrallyClosedIn C L
  generic : 0 ≤ D
  special : 0 ≤ d
  positive : 0 < Divisor.degree D
  degree : Divisor.degree d = Divisor.degree D
  plain : Carries r D d ∅ ∅
  onto : Function.Surjective v
  spherical : Spherical v

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

namespace Specialization
variable (H : Specialization P r C D d)

include H

theorem compare_any {D' : Divisor K B} {d' : Divisor S E} (hb : BaseFits r D' d' A a) :
    finrank K (riemannRochSpace (pull K Y D' A)) ≤
      Fintype.card I * finrank S (sections S (pull C L d' a)) := by
  let _ := finiteDimensional_riemannRochSpace H.hY (pull K Y D' A)
  let _ := finite_sections S H.hL (pull C L d' a)
  have h := H.compat.specialize H.hY H.hL hb
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    h.comparison H.onto H.spherical

theorem asymptotic (hb : Carries r D d A a) :
    ∀ᶠ n : ℕ in atTop,
      2*n*Divisor.degree D*finrank B Y - nu K K Y - 2*reducedDegree K (fibre K Y A) ≤
        (Fintype.card I:ℤ)*(2*n*Divisor.degree D*finrank E L - nu S C L -
          2*reducedDegree S (fibre C L a)) := by
  filter_upwards [hb,growth H.hB H.hY H.hy H.positive A,
    growth H.hE H.hL H.hl (D := d) (H.degree.symm ▸ H.positive) a] with n hn hg hs
  rw [H.degree] at hs
  rw [← hg,← hs,mul_left_comm (Fintype.card I:ℤ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast H.compare_any hn

end Specialization
end AWC.Curve
