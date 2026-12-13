module

public import AWC.GeometricConnected
public import AWC.MixedHurwitz

/-!
# Bounding and eliminating the difference of Euler characteristics

Use only two section comparisons. No selection by relative ramification
indices is needed. Vanishing at all the marks gives the upper bound, and
the unmarked comparison gives nonnegativity.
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


include H

theorem gap_bound (hm : finrank B Y = Fintype.card I * finrank E L) (hb : Carries r D d A a)
    {n err : ℤ} (hg : markedNu K (fibre K Y A) = n*finrank B Y)
    (hs : n*finrank E L ≤ markedNu S (fibre C L a) + err*finrank E L) :
    nu K K Y - (Fintype.card I:ℤ)*nu S C L ≤ 2*err*finrank B Y := by
  have hv := H.constant_le hm hb
  have hh := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg (Fintype.card I))
  rw [markedNu,hm,Nat.cast_mul] at hg
  rw [markedNu] at hh
  rw [hm,Nat.cast_mul]
  linarith only [hv,hg,hh]

theorem no_gap (hm : finrank B Y = Fintype.card I * finrank E L) (hb : Carries r D d A a)
    {n err index : ℤ} (hg : markedNu K (fibre K Y A) = n*finrank B Y)
    (hs : n*finrank E L ≤ markedNu S (fibre C L a) + err*finrank E L)
    (hi : index ∣ nu K K Y - (Fintype.card I:ℤ)*nu S C L)
    (hn : 2*err*finrank B Y < index) :
    (Fintype.card I:ℤ)*nu S C L = nu K K Y ∧ Subsingleton I := by
  have hu := H.nu_le hm
  have he := H.gap_bound hm hb hg hs
  have hz : (Fintype.card I:ℤ)*nu S C L = nu K K Y := by
    by_contra h
    exact (he.trans_lt hn).not_ge (Int.le_of_dvd (sub_pos.mpr (lt_of_le_of_ne hu h)) hi)
  exact ⟨hz,H.connected hm hz⟩

theorem fibre_le [Subsingleton I] (hm : finrank B Y = Fintype.card I * finrank E L)
    (he : (Fintype.card I : ℤ)*nu S C L = nu K K Y) (hb : Carries r D d A a) :
    reducedDegree S (fibre C L a) ≤ reducedDegree K (fibre K Y A) := by
  have hh := H.constant_le hm hb
  rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,fun _ => Subsingleton.elim _ _⟩,
    Nat.cast_one,one_mul] at he hh
  linarith only [hh,he]

end Specialization
end AWC.Curve
