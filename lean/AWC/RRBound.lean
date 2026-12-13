module

public import AWC.RRCount
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Choosing the auxiliary pole bound and the Frobenius power -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {p s : ℕ} [ExpChar S p] [ExpChar L p] [FiniteDimensional S C]
    [FiniteDimensional E L] {x : Eˣ} {c : I → S}


theorem genus_one_upper {D : Divisor S E} (hd : largeEnough S D)
    (hg : 1 ≤ genus S E) : (Divisor.dim D : ℤ) ≤ Divisor.degree D := by
  have h := hd D le_rfl
  rw [section_dim,nu,Module.finrank_self,one_mul] at h
  push_cast at h
  linarith

theorem auxiliary_size (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L)
    (hg : 1 ≤ genus S E) {D Q : ℕ} (hq : 0 < Q) (hd : 0 < D)
    (hx : Divisor.degree (Divisor.poles hE x) = D) :
    ∃ N : ℕ, largeEnough S (N • Divisor.poles hL (liftUnit L x)) ∧
      Divisor.dim (((N+1)*Q) • Divisor.poles hE x) ≤ (N+1)*Q*D := by
  have hu : 0 < Divisor.degree (Divisor.poles hE x) := hx.symm ▸ (by exact_mod_cast hd)
  have hv : 0 < Divisor.degree (Divisor.poles hL (liftUnit L x)) := by
    have hp := pole_degree hE hL x
    have ht : 0 < (finrank E L : ℤ) := by exact_mod_cast (finrank_pos (R := E) (M := L))
    exact pos_of_mul_pos_right (hp.symm ▸ mul_pos ht hu) (Int.natCast_nonneg _)
  obtain ⟨m,hm⟩ := sections_eventual S hL hl hv
  obtain ⟨n,hn⟩ := sections_eventual S hE he hu
  let N := max m n
  refine ⟨N,hm N (le_max_left _ _),?_⟩
  have hN : n ≤ (N+1)*Q := (le_max_right m n).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hq))
  have ht := genus_one_upper (hn _ hN) hg
  rw [degree_scale,hx] at ht
  exact_mod_cast ht

namespace Marks
theorem bound (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] [IsPurelyInseparable E L]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hq : finrank E L = p^s) (hf : ∀ i, M.r i * f S (M.P i) = finrank E L)
    (ha : powerDegree S p s ≤ Fintype.card J * finrank E L)
    {D : ℕ} (hd : 0 < D) (hx : Divisor.degree (Divisor.poles hE x) = D) :
    (∑ i, ((finrank E L - f S (M.P i) : ℕ) : ℤ)) ≤ nu S C L + 2*D*finrank E L := by
  let _ := (algebraMap E L).expChar (algebraMap E L).injective p
  have hr (i : I) : M.r i ∣ p^s := ⟨_, ((hf i).trans hq).symm⟩
  obtain ⟨N,h₁,h₂⟩ := auxiliary_size hE hL he hl hg (pow_pos (expChar_pos L p) s) hd hx
  exact M.count A hE hL N (TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow E L p hq.le)
    hr hf ha hx h₁ h₂

end Marks
end AWC.Curve
