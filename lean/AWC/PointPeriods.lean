module

public import AWC.Marking
public import AWC.EmbeddingPeriods

/-! # Translation forces a degree multiple over any finite field of definition -/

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

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L] [IsScalarTower κ T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]

open Module
variable {R : Type} [Field R] [Algebra T R] [Algebra κ R] [IsScalarTower κ T R]
    [DecidableEq R] {d : Gal(R/κ)}

omit [DecidableEq κ] [DecidableEq T] in
theorem embed_transport (hd : Extends d.toRingEquiv δ.toRingEquiv)
    (ht : Extends τ.toRingEquiv δ.toRingEquiv)
    (e : R →ₐ[T] L) (Y : (W⁄R).toAffine.Point) :
    change ((embedMove hd ht e).restrictScalars κ) (act d Y) =
      act τ (change (e.restrictScalars κ) Y) := by
  have he : ((embedMove hd ht e).restrictScalars κ).comp d.toAlgHom =
      τ.toAlgHom.comp (e.restrictScalars κ) := by
    ext x
    change τ (e (d.symm (d x))) = τ (e x)
    rw [d.symm_apply_apply]
  unfold act change
  rw [Affine.Point.map_map,Affine.Point.map_map,he]

variable (H : Marking W T L Γ p n)

omit [DecidableEq L] in
theorem Marking.divides [IsAlgClosed L] [W.IsElliptic]
    [FiniteDimensional T R] (hp : addOrderOf P = n) (i : ℕ)
    (hd : Extends d.toRingEquiv (H.δ^i).toRingEquiv) (Y : (W⁄R).toAffine.Point)
    (h : act d Y = Y - i • base R P) : n ∣ i * finrank T R := by
  classical
  obtain ⟨s⟩ := (constant_good H.r W).special
  let g (e : R →ₐ[T] L) := s.hom (change (e.restrictScalars κ) Y)
  have ht : Extends (H.τ^i).toRingEquiv (H.δ^i).toRingEquiv := pow_ext H.over i
  have hg (e : R →ₐ[T] L) : g (embedMove hd ht e) = g e + i • P := by
    have he := congrArg s.hom (embed_transport hd ht e Y)
    rw [h,map_sub,map_nsmul,change_base,map_sub,map_nsmul,s.constant,
      invariant_pow s H.motion] at he
    exact sub_eq_iff_eq_add.mp he
  have hu := translation_degree hd ht g _ hg
  rw [← hp,mul_comm,addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hu

end AWC.Ell
