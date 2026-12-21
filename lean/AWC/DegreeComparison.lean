-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SectionGrowth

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

section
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

end

/-!
## Equality of Euler characteristics forces a single prolongation

A sufficiently large section can attain the permitted pole at any
place. The section multiplier test then applies to the doubled divisor.
-/

namespace Specialization
variable (H : Specialization P r C D d)

include H

omit [Fintype I] [Nonempty I] in
theorem plain_fits (n : ℕ) (h : BaseFits r (n • D) (n • d) ∅ ∅) :
    P.InSpace (riemannRochSpace (n • Divisor.conorm K Y D))
      (fun _ => sections S (n • Divisor.conorm C L d)) := by
  have hh := H.compat.specialize H.hY H.hL h
  rw [pull_empty,map_nsmul] at hh
  simpa only [pull_empty,map_nsmul] using hh

omit [Fintype I] [Nonempty I] in
theorem double_fits (n : ℕ) (h : BaseFits r ((n+n) • D) ((n+n) • d) ∅ ∅) :
    P.ProductFits (riemannRochSpace (n • Divisor.conorm K Y D))
      (fun _ => sections S (n • Divisor.conorm C L d + n • Divisor.conorm C L d)) := by
  have hu := H.plain_fits (n+n) h
  rw [add_smul] at hu
  intro x y hb i
  have hh := hu ⟨_,mul_mem_riemannRochSpace_add x.property y.property⟩ hb i
  rw [add_smul] at hh
  exact hh

theorem connected_at (n : ℕ) (h : BaseFits r (n • D) (n • d) ∅ ∅)
    (h₂ : BaseFits r ((n+n) • D) ((n+n) • d) ∅ ∅)
    (ha : Attained (n • Divisor.conorm C L d))
    (hd : (Fintype.card I : ℤ) * (2 * (finrank S (sections S (n • Divisor.conorm C L d)):ℤ)) ≤
      2 * (finrank K (sections K (n • Divisor.conorm K Y D)) : ℤ)) :
    Subsingleton I := by
  let _ := finiteDimensional_riemannRochSpace H.hY (n • Divisor.conorm K Y D)
  let _ := finite_sections S H.hL (n • Divisor.conorm C L d)
  have hn : riemannRochSpace (n • Divisor.conorm K Y D) ≠ ⊥ := by
    have hm := one_mem_riemannRochSpace_iff.mpr
      (nsmul_nonneg (Divisor.conorm_nonneg K Y H.generic) n)
    exact (Submodule.ne_bot_iff _).mpr ⟨1,hm,one_ne_zero⟩
  refine (H.plain_fits n h).connected H.onto H.spherical hn ?_ (H.double_fits n h₂)
    (fun _ z hz => ha.mult z hz)
  rw [mul_left_comm] at hd
  have ht := le_of_mul_le_mul_left hd (by norm_num)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have he : Fintype.card I * finrank S (sections S (n • Divisor.conorm C L d)) ≤
      finrank K (sections K (n • Divisor.conorm K Y D)) := by exact_mod_cast ht
  exact he

theorem connected (hm : finrank B Y = Fintype.card I * finrank E L)
    (he : (Fintype.card I : ℤ)*nu S C L = nu K K Y) : Subsingleton I := by
  have hpos : 0 < Divisor.degree d := H.degree.symm ▸ H.positive
  obtain ⟨s,hs⟩ := attained_eventual H.hL H.hl (Divisor.conorm_nonneg C L H.special)
    (pull_positive H.hE hpos)
  obtain ⟨m,hm'⟩ := eventually_atTop.mp H.plain
  obtain ⟨n,hn,hs',hY,hL⟩ := ((eventually_ge_atTop m).and ((eventually_ge_atTop s).and
    ((growth_plain H.hB H.hY H.hy H.positive).and (growth_plain H.hE H.hL H.hl hpos)))).exists
  apply H.connected_at n (hm' n hn) (hm' (n+n) (by omega)) (hs n hs')
  rw [hL,hY,H.degree,hm,Nat.cast_mul,← he]
  exact le_of_eq (by ring)

end Specialization

end AWC.Curve
