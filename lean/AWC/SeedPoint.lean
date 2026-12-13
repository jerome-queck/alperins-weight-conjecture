module

public import AWC.MarkSpans

/-! # A moving point on a constant elliptic curve with periodic coordinates -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (xCoord_some yCoord_some nonsingular_coords some_coords eq_of_coords
  eq_or_eq_neg_of_xCoord_eq some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {D Γ : Type} [Field D] [Algebra κ D] [Algebra D L] [IsScalarTower κ D L]
  [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ} {a : FinalResidue κ w}

theorem invariant_pow (s : Special a.toReduction (W⁄L) W)
    (h : Lifts a.toReduction τ.toRingEquiv (RingEquiv.refl κ))
    (Q : (W⁄L).toAffine.Point) (i : ℕ) : s.hom (act (τ^i) Q) = s.hom Q := by
  induction i with
  | zero => rw [pow_zero,act_one]
  | succ i ih => rw [pow_succ',act_mul,s.invariant h,ih]

theorem seed_point [IsAlgClosed L] [W.IsElliptic] (R : W.toAffine.Point)
    (hn : R ≠ 0) (hs : Simple W R.xCoord R.yCoord)
    (H : LexField.Parameters κ D L Γ R.xCoord n) :
    ∃ Q : (W⁄L).toAffine.Point, Q.xCoord = algebraMap D L H.z ∧
      Moving Q ∧ (H.τ^n) Q.yCoord = Q.yCoord := by
  obtain ⟨s⟩ := (constant_good H.r W).special
  have hb : H.w (algebraMap D L H.z) ≤ 1 := by
    rw [← sub_add_cancel (algebraMap D L H.z) (algebraMap κ L R.xCoord)]
    exact H.w.map_add_le H.close.le (H.r.bound _)
  have he := ((H.r.toReduction.eq hb (H.r.bound _)).mpr H.close).trans (H.r.constants _)
  obtain ⟨Q,hq,hx⟩ := (constant_good H.r W).lift_x R hn s _ hb he
  change s.hom Q = R at hq
  refine ⟨Q,hx,?_,?_⟩
  · intro P hp
    rw [hp,s.constant] at hq
    subst P
    rw [hp,base_x,IsScalarTower.algebraMap_apply κ D L] at hx
    exact H.ne ((algebraMap D L).injective hx.symm)
  have hz : s.hom Q ≠ 0 := hq.trans_ne hn
  have hq' : Simple W (s.hom Q).xCoord (s.hom Q).yCoord := by rwa [hq]
  have h' : Q.xCoord = (act (H.τ^n) Q).xCoord := by
    rw [act_x,hx,pow_ext H.over,H.period,AlgEquiv.one_apply]
  have e := s.unique hz hq' (invariant_pow s H.motion Q n).symm h'
  rw [← act_y,← e]

theorem seed_hull [IsAlgClosed L] [Algebra.IsAlgebraic D L] [W.IsElliptic] (hn : 0 < n)
    (R : W.toAffine.Point) (hr : R ≠ 0) (hs : Simple W R.xCoord R.yCoord)
    (H : LexField.Parameters κ D L Γ R.xCoord n) :
    ∃ (E : IntermediateField D L) (σ : Gal(E/κ)) (_ : DecidableEq E)
        (Q : (W⁄E).toAffine.Point),
      Module.Finite D E ∧ σ^n = 1 ∧
      Extends H.τ.toRingEquiv σ.toRingEquiv ∧ Moving Q ∧ Spans Q σ n := by
  classical
  obtain ⟨Y,hx,hm,hy⟩ := seed_point R hr hs H
  obtain ⟨E,σ,hf,hσ,hσ',hy',hfull⟩ := orbit_hull hn H.over H.period hy
  let f := E.val.restrictScalars κ
  have hx' : Y.xCoord ∈ E := hx.symm ▸ E.algebraMap_mem H.z
  obtain ⟨Q,he⟩ := (Affine.Point.exists_map_eq_iff Y f).mpr
    ⟨⟨⟨_,hx'⟩,rfl⟩,⟨⟨_,hy'⟩,rfl⟩⟩
  change change f Q = Y at he
  rw [← he,change_x] at hx
  rw [← he,change_y] at hfull
  refine ⟨E,σ,inferInstance,Q,hf,hσ,hσ',?_,spans_of_hull (Q:=Q) H hσ' hx hfull⟩
  intro P h
  exact hm P (he.symm.trans ((congrArg (change f) h).trans (change_base _ _)))

end AWC.Ell
