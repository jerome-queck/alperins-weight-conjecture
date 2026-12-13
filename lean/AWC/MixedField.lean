module

public import AWC.GaloisLift

/-! # A spherically complete mixed characteristic field of the desired size -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Cardinal
variable {A K L Γ κ S T : Type} [Field A] [Field K] [Field L] [Field κ] [Field S] [Field T]
    [LinearOrderedCommGroupWithZero Γ] {a : Valuation A Γ} {v : Valuation K Γ} {w : Valuation L Γ}

structure Complete (v : Valuation K Γ) : Prop where
  char : CharZero K
  card : #K = 𝔠
  onto : Surjective v
  root : RootClosed v
  spherical : Spherical v

theorem continuum_algebraic (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (h : #K = 𝔠) : #L = 𝔠 := by
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans ?_) ?_
  · rw [h];exact max_le le_rfl aleph0_le_continuum
  · rw [← h];exact mk_le_of_injective (algebraMap K L).injective

theorem Complete.finite [Algebra K L] [FiniteDimensional K L]
    (h : Complete v) (hw : ∀ b, w (algebraMap K L b) = v b) : Complete w := by
  let _ := h.char
  refine ⟨Algebra.charZero_of_charZero K L,continuum_algebraic L h.card,fun γ => ?_,
    root_finite h.onto h.root hw,spherical_finite h.spherical h.onto hw⟩
  obtain ⟨b,rfl⟩ := h.onto γ
  exact ⟨_,hw b⟩

theorem mixed_field [IsAlgClosed A] [Countable A] [Countable Γ] [Countable κ]
    [CharZero A] {p : ℕ} [Fact p.Prime] (r : Reduction a κ) (ho : Surjective a) (hp : a p < 1)
    (S : Type) [Field S] [Countable S] [Algebra κ S] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra A K) (v : Valuation K Γ) (q : Reduction v S),
      Prolongation r q ∧ Complete v := by
  obtain ⟨K,_,_,v,q,h,hs,⟨i⟩⟩ := prescribe r S
  have hl : 0 < v (algebraMap A K (p:A)) := by
    rw [h.over]
    exact pos_of_ne_zero (a.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have he := spherical_card hs hl ((h.over p).trans_lt hp)
  refine ⟨K,inferInstance,inferInstance,v,q,h,Algebra.charZero_of_charZero A K,
    le_antisymm ((mk_le_of_injective i.injective).trans (hyper_bound A)) he,fun γ => ?_,
    root_finite ho (closed_values a) h.over,hs⟩
  obtain ⟨b,rfl⟩ := ho γ
  exact ⟨_,h.over b⟩

end AWC.Valued
