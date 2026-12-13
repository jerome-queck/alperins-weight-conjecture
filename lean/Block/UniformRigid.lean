module

public import AWC.Rigid

/-! # Simultaneous rigidity for every degree up to a given bound -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open AWC.Ell
open scoped Classical
universe u
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
    {A : WeierstrassCurve F} [A.IsElliptic]
    {P : A.toAffine.Point} {β : Gal(K/F)} {X : (A⁄K).toAffine.Point}
    {n j p b d : ℕ}

theorem room_le {e : ℕ} (h : Room p b d n) (he : e ≤ d) : Room p b e n := by
  obtain ⟨ha,z,hz,hb⟩ := h
  refine ⟨by omega,z,hz,lt_of_le_of_lt ?_ hb⟩
  exact Nat.mul_le_mul (by omega) he

variable {κ T Γ : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] [LinearOrderedCommGroupWithZero Γ]
    {W : WeierstrassCurve κ} [W.IsElliptic] {Q : W.toAffine.Point}
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ] [Algebra κ L]
    [Algebra T L] [IsScalarTower κ T L] [Fact p.Prime] [CharP κ p] [CharP T p]
    [IsAlgClosed κ] [IsAlgClosed L]

set_option maxHeartbeats 1000000 in
theorem uniform_rigid (H : Marking W T L Δ p n) (hm : Room p b d n)
    (ha : Good a A W) (s : Special a A W) (o : Prolongation a q) (hv : Complete v)
    (h : Lifts q β.toRingEquiv H.δ.toRingEquiv) (hb : β^n = 1)
    (hp : addOrderOf P = n) (hq : addOrderOf Q = n)
    (he : s.hom P = Q) :
    ∃ X, ∀ e ≤ d, Rigid p b e n P β X := by
  have hg := ha.extend o
  obtain ⟨s'⟩ := hg.special
  obtain ⟨X,hx⟩ := hg.lift hv.spherical H.Q H.moving.ne H.moving.simple s'
  have hi := H.injective hq
  have hh (i : Fin n) : s'.hom (Ell.mark P β X i.val) = H.point Q i :=
    s.marks o s' h he hx _
  refine ⟨X,fun e he' => ⟨Nat.zero_lt_of_lt hm.enough,hp,hb,?_,?_,?_⟩⟩
  · intro i k e
    exact hi ((hh i).symm.trans ((congrArg s'.hom e).trans (hh k)))
  · intro i e
    exact (H.point_moving Q i).ne (by rw [← hh,e,map_zero])
  intro R _ _ _ _ _ _ j σ hσ Y _ _ _ _ _ _ hd hc hy hr τ ht
  obtain ⟨S,_,_,w,r,op,hw,hf,heq⟩ := extend_constants q hv R
  let _ := hf
  let _ : Algebra κ S := ((algebraMap T S).comp (algebraMap κ T)).toAlgebra
  let _ : IsScalarTower κ T S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := charP_of_injective_algebraMap (algebraMap T S).injective p
  let _ : DecidableEq S := Classical.decEq S
  obtain ⟨ρ,hρ,hl⟩ := motion_over hv op h hσ
  rw [← heq]
  by_contra hj
  exact H.obstruct (hd.symm ▸ room_le hm he') ha s o s' op hw h hb hp hq he hx hσ hρ hl hj hc hy hr ht

end AWC.Block.Marked
