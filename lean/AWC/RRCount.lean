module

public import AWC.RRTarget

/-! # The pole count for Riemann–Roch spaces -/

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


namespace Marks

omit [Fintype I] [Nonempty I] [Nonempty J] [FiniteDimensional S C] in
theorem pull_le (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (N : ℕ)
    (hq : ∀ y : L, y^(p^s) ∈ (algebraMap E L).range) (i : I) :
    (M.data hL N A).extra i ≤ target (iterateFrobenius S p s).fieldRange L
      (((N+1)*p^s) • Divisor.poles hE x) := by
  refine M.data_le hL N A ?_ i
  intro j t y z hz
  apply target_mem hE hL _ x _ hz
  have hm (b : S) : algebraMap S L b ∈ (algebraMap E L).range :=
    ⟨_,(IsScalarTower.algebraMap_apply S E L b).symm⟩
  exact mul_mem (hq y) (mul_mem (hm _) (pow_mem (sub_mem (show algebraMap E L x ∈
    (algebraMap E L).range from ⟨x,rfl⟩) (hm _)) _))

theorem count (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (N : ℕ)
    (hq : ∀ y : L, y^(p^s) ∈ (algebraMap E L).range)
    (hr : ∀ i, M.r i ∣ p^s) (hf : ∀ i, M.r i * f S (M.P i) = finrank E L)
    (ha : powerDegree S p s ≤ Fintype.card J * finrank E L)
    {D : ℕ} (hx : Divisor.degree (Divisor.poles hE x) = D)
    (hl : largeEnough S (N • Divisor.poles hL (liftUnit L x)))
    (he : Divisor.dim (((N+1)*p^s) • Divisor.poles hE x) ≤ (N+1)*p^s*D) :
    (∑ i, ((finrank E L - f S (M.P i) : ℕ) : ℤ)) ≤ nu S C L + 2*D*finrank E L := by
  let k := (iterateFrobenius S p s).fieldRange
  let Z := target k L (((N+1)*p^s) • Divisor.poles hE x)
  let _ : FiniteDimensional k Z := target_finite hE _
  let U := M.data hL N A
  let _ : FiniteDimensional S U.B := finite_sections S hL _
  let _ : ∀ i t, FiniteDimensional S (U.D i t) := fun _ _ => finite_sections S hL _
  have hB : 2 * (finrank S U.B : ℤ) + nu S C L = 2*N*D*finrank E L := by
    have hh := hl _ le_rfl
    rw [degree_scale] at hh
    have hp := pole_degree hE hL x
    rw [hx] at hp
    refine hh.trans ?_
    rw [show 2*(finrank S C:ℤ)*((N:ℤ)*Divisor.degree (Divisor.poles hL (liftUnit L x))) =
      2*N*(finrank S C * Divisor.degree (Divisor.poles hL (liftUnit L x))) by ring,hp]
    ring
  exact inseparable_bound U M.r (fun i => f S (M.P i)) (pow_pos (expChar_pos L p) s).ne'
    hr hf _ hB (M.data_dim hL N A hl) (M.pull_le A hE hL N hq)
    ((target_dim hE _).trans (Nat.mul_le_mul ha he))

end Marks
end AWC.Curve
