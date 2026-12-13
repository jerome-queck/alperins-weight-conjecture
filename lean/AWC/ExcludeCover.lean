module

public import AWC.ResidueLower

/-!
# Excluding a Galois cover when the index is large

The hypotheses concern the two base curves, ramification in characteristic
zero, and a divisibility of Euler characteristics. All residue extensions,
their degrees and possible inseparability are handled in the proof.
-/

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

end Specialization

theorem marked_elliptic {J : Type*} [Fintype J] {T : J → Place S E}
    (hg : genus S E = 1) (hi : Function.Injective T) (hp : ∀ i, (T i).degree = 1) :
    markedNu S (labels T) = Fintype.card J := by
  rw [markedNu,reducedDegree_self,labels_degree hi hp,nu,hg]
  norm_num

namespace Specialization
variable (H : Specialization P r C D d)
open IntermediateField
variable {κ J : Type*} [Field κ] [Algebra κ E] [Fintype J]
    {p h : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {x : Eˣ} [Algebra.IsSeparable S⟮(x:E)⟯ E] {c : J → S}
include H

theorem exclude [CharZero K] (hc : CoreFree p Gal(Y/B)) (hw : Function.Injective w)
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
    {m : ℤ} (hm : m ∣ nu K K Y - (Fintype.card I : ℤ)*nu S C L)
    (hm' : 2*(2*(finrank S⟮(x:E)⟯ E : ℤ) + h)*finrank B Y < m) : False := by
  have hu := H.lower (κ := κ) (c := c) hw he hg.ge hx hs hd hn T hi ho hp
  have hd' := H.degree_eq hw
  have ht := marked_charZero H.hB H.hY hB H.hy (labels t) ha
  rw [marked_elliptic hG hit hpt,mul_comm] at ht
  obtain ⟨heq,hsub⟩ := H.no_gap hd' hb ht hu hm hm'
  let _ := charP_of_injective_algebraMap (algebraMap S L).injective p
  exact H.not_galois hd' heq he hb (by rw [marked_elliptic hg hi hp,mul_comm]; exact ht)
    (mem_labels.mpr ⟨j,rfl⟩) (mem_labels.mpr ⟨j,rfl⟩) (hpt j) (hp j) hj hj' hr (H.galois hw hc)

end Specialization
end AWC.Curve
