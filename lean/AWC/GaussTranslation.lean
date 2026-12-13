module

public import AWC.GaussMotion
public import AWC.WeightedPeriods
public import AWC.OrbitFamily

/-! # Translation at a point of good reduction preserves the Gauss valuation -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open scoped WeierstrassCurve
variable {F κ K S Γ : Type} [Field F] [Field κ] [Field K] [Field S]
    [LinearOrderedCommGroupWithZero Γ] [Algebra F K] [Algebra κ S]
    [DecidableEq F] [DecidableEq κ] [DecidableEq K] [DecidableEq S]
    {A : WeierstrassCurve F} {W : WeierstrassCurve κ} [A.IsElliptic] [W.IsElliptic]
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v S}
    {u : Valuation (FF A K) Γ} {r : Reduction u (FF W S)}
    {β : Gal(K/F)} {δ : Gal(S/κ)} {P : A.toAffine.Point} {Q : W.toAffine.Point}

attribute [local instance 2000] Algebra.toSMul

theorem Gauss.shift (h : Gauss q (A⁄K) (W⁄S) r) (ha : Good a A W)
    (b : Prolongation a q) (s : Special a A W) (he : s.hom P = Q)
    (hl : Lifts q β.toRingEquiv δ.toRingEquiv) :
    Lifts r (Ell.shift β P) (Ell.shift δ Q) := by
  let _ := fieldAlgebra A K
  let _ := fieldAlgebra W S
  let _ : IsScalarTower F K (FF A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower κ S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e := b.trans h.over
  obtain ⟨s'⟩ := (ha.extend e).special
  have hn := s'.nonzero.mpr ⟨generic_ne (W:=A) (T:=K),by rw [generic_x];exact h.x.1⟩
  have hg : s'.hom (generic A K) = generic W S := by
    apply Affine.Point.eq_of_coords hn generic_ne
    · rw [(s'.info hn).2.1,generic_x,generic_x,h.x.2]
    · rw [(s'.info hn).2.2,generic_y,generic_y,h.y.2]
  have hm : s'.hom (act (liftShift β P) (generic A K)) = act (liftShift δ Q) (generic W S) := by
    rw [generic_shift,generic_shift,map_sub,hg,s.extend s' e,he]
  have hn' : s'.hom (act (liftShift β P) (generic A K)) ≠ 0 := by
    rw [hm,act,change_ne]
    exact generic_ne
  have hx := (s'.nonzero.mp hn').2
  obtain ⟨hy,hx',hy'⟩ := s'.info hn'
  simp only [hm,act,change_x,change_y,generic_x,generic_y] at hx hy hx' hy'
  exact h.motion hl (shift_over _ _) (shift_over _ _) ⟨hx,hx'.symm⟩ ⟨hy,hy'.symm⟩

end AWC.Ell
