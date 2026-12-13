module

public import AWC.Specialization

/-! # Leading coefficients and constant terms of the dimension comparison -/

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


theorem leading {D m b N k c : ℤ} (hd : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop, 2*n*D*m - b ≤ N*(2*n*D*k-c)) : m ≤ N*k := by
  by_contra! he
  have h₁ : 1 ≤ D * (m-N*k) := Int.add_one_le_of_lt (mul_pos hd (sub_pos.mpr he))
  obtain ⟨n,hn,h₂⟩ := (h.and (eventually_ge_atTop ((b-N*c).toNat+1))).exists
  have h₃ : b-N*c < n := by omega
  linarith only [h₃,hn,mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg n),Int.natCast_nonneg n]

include H

theorem degree_le : finrank B Y ≤ Fintype.card I * finrank E L := by
  have hm : ∀ᶠ n : ℕ in atTop,
      2*n*Divisor.degree D*finrank B Y - nu K K Y ≤
        (Fintype.card I:ℤ)*(2*n*Divisor.degree D*finrank E L - nu S C L) := by
    filter_upwards [H.asymptotic H.plain] with n hn
    have h₁ : fibre K Y (∅ : Finset (Place K B)) = ∅ := by ext; simp [mem_fibre]
    have h₂ : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
    simpa only [h₁,h₂,reducedDegree,ofFinset_empty,map_zero,mul_zero,sub_zero] using hn
  exact_mod_cast leading H.positive hm

theorem constant_le (hm : finrank B Y = Fintype.card I * finrank E L) (hb : Carries r D d A a) :
    (Fintype.card I : ℤ)*(nu S C L + 2*reducedDegree S (fibre C L a)) ≤
      nu K K Y + 2*reducedDegree K (fibre K Y A) := by
  obtain ⟨n,hn⟩ := (H.asymptotic hb).exists
  rw [hm,Nat.cast_mul] at hn
  linarith only [hn]

theorem nu_le (hm : finrank B Y = Fintype.card I * finrank E L) :
    (Fintype.card I : ℤ)*nu S C L ≤ nu K K Y := by
  have h₁ : fibre K Y (∅ : Finset (Place K B)) = ∅ := by ext; simp [mem_fibre]
  have h₂ : fibre C L (∅ : Finset (Place S E)) = ∅ := by ext; simp [mem_fibre]
  simpa only [h₁,h₂,reducedDegree,ofFinset_empty,map_zero,mul_zero,add_zero] using
    H.constant_le hm H.plain

end Specialization
end AWC.Curve
