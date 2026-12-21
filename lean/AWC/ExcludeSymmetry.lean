-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SphereFinite
public import AWC.BranchIndex

/-! # The obstruction to lifting a symmetry with large periods -/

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
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

namespace Specialization
variable (H : Specialization P r C D d)

open IntermediateField
variable {κ J : Type*} [Field κ] [Algebra κ E] [Fintype J]
    {p h : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {x : Eˣ} [Algebra.IsSeparable S⟮(x:E)⟯ E] {c : J → S}
include H

theorem forbid [CharZero K] (hc : CoreFree p Gal(Y/B)) (hw : Function.Injective w)
    (he : IsIntegrallyClosedIn S E) (hg : genus S E = 1)
    (hx : Transcendental S (x:E))
    (hs : ∀ b, powerDegree S p b = (p^b)^Fintype.card J)
    (hd : LabelBound κ (x:E) c p h (finrank B Y))
    (hn : h < Fintype.card J)
    (T : J → Place S E) (hi : Function.Injective T)
    (ho : ∀ i, 0 < (T i).ord (localCoord (x:E) c i))
    (hp : ∀ i, (T i).degree = 1)
    (hB : IsIntegrallyClosedIn K B) (hG : genus K B = 1)
    (t : J → Place K B) (hit : Function.Injective t) (hpt : ∀ i, (t i).degree = 1)
    (ha : ∀ Q : Place K Y, Place.restrict K B Q ∉ labels t → Place.ramificationIdx B Q = 1)
    (hb : Carries r D d (labels t) (labels T))
    (j : J) (hr : ∀ Q : Place K Y, Place.restrict K B Q = t j → p ∣ Place.ramificationIdx B Q)
    (hj : Carries r D d {t j} {T j})
    (hj' : Carries r D d (unmark (labels t) (t j)) (unmark (labels T) (T j)))
    {m : ℕ} {τ : Y ≃+* Y} {σ : B ≃+* B} {ρ : E ≃+* E} {δ : S ≃+* S}
    (hext : Extends τ σ) (hρ : Extends ρ δ)
    (hlift : Lifts r σ ρ) (hfin : IsOfFinOrder ρ)
    (hmn : m ∣ Fintype.card J)
    (hstable : ∀ V ∈ labels T, Place.equivOfRingEquiv δ ρ hρ V ∈ labels T)
    (hper : ∀ Q : Place S E, ∀ i : ℕ, FixesPlace (ρ^i) Q → m ∣ i * Q.degree)
    (hm : (2*finrank S⟮(x:E)⟯ E + h)*finrank B Y < m) : False := by
  let i := Classical.arbitrary I
  obtain ⟨a,ha'⟩ := (H.compat.prolong i).exists_extension (H.compat.onto H.onto) hext hlift
  have hrm := residual_index ha' hρ hfin H.hL H.hl hstable hper
  exact H.exclude (κ := κ) (c := c) hc hw he hg hx hs hd hn T hi ho hp hB hG t hit hpt ha
    hb j hr hj hj' (Int.natCast_dvd_natCast.mpr hmn) hrm (by exact_mod_cast hm)

end Specialization
end AWC.Curve
