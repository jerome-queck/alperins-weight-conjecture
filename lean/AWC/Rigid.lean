module

public import AWC.MarkObstruction

/-! # A characteristic-zero obstruction over every finite extension of constants -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
    {A : WeierstrassCurve F} [A.IsElliptic]
    {P : A.toAffine.Point} {β : Gal(K/F)} {X : (A⁄K).toAffine.Point}
    {n j p b d : ℕ}

structure Rigid (p b d n : ℕ) (P : A.toAffine.Point) (β : Gal(K/F))
    (X : (A⁄K).toAffine.Point) : Prop where
  positive : 0 < n
  order : addOrderOf P = n
  period : β^n = 1
  distinct : Injective fun i : Fin n => mark P β X i.val
  affine : ∀ i : Fin n, mark P β X i.val ≠ 0
  exclude : ∀ (R : Type) [Field R] [DecidableEq R] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [FiniteDimensional K R] (j : ℕ) (σ : Gal(R/F)),
    Extends σ.toRingEquiv (β^j).toRingEquiv →
    ∀ (Y : Type) [Field Y] [Algebra R Y] [Algebra (FF A R) Y]
      [IsScalarTower R (FF A R) Y] [FiniteDimensional (FF A R) Y] [IsGalois (FF A R) Y],
      finrank (FF A R) Y = d → CoreFree p Gal(Y/FF A R) → IsIntegrallyClosedIn R Y →
      Branches p Y (marks R P β X n) →
      ∀ (τ : Y ≃+* Y), Extends τ (shift σ (j • P)) → p^b ∣ j*finrank K R

variable {κ T Γ : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] [LinearOrderedCommGroupWithZero Γ]
    {W : WeierstrassCurve κ} [W.IsElliptic] {Q : W.toAffine.Point}
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ] [Algebra κ L]
    [Algebra T L] [IsScalarTower κ T L] [Fact p.Prime] [CharP κ p] [CharP T p]
    [IsAlgClosed κ] [IsAlgClosed L]

set_option maxHeartbeats 1000000 in
theorem Marking.rigid (H : Marking W T L Δ p n) (hm : Room p b d n)
    (ha : Good a A W) (s : Special a A W) (o : Prolongation a q) (hv : Complete v)
    (h : Lifts q β.toRingEquiv H.δ.toRingEquiv) (hb : β^n = 1)
    (hp : addOrderOf P = n) (hq : addOrderOf Q = n)
    (he : s.hom P = Q) :
    ∃ X, Rigid p b d n P β X := by
  have hg := ha.extend o
  obtain ⟨s'⟩ := hg.special
  obtain ⟨X,hx⟩ := hg.lift hv.spherical H.Q H.moving.ne H.moving.simple s'
  have hi := H.injective hq
  have hh (i : Fin n) : s'.hom (mark P β X i.val) = H.point Q i :=
    s.marks o s' h he hx _
  refine ⟨X,Nat.zero_lt_of_lt hm.enough,hp,hb,?_,?_,?_⟩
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
  exact H.obstruct (hd.symm ▸ hm) ha s o s' op hw h hb hp hq he hx hσ hρ hl hj hc hy hr ht

end AWC.Ell
