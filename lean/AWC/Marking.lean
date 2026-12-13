module

public import AWC.SeedPoint

/-! # Cyclic marks separated by a second specialisation -/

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

structure Marking (W : WeierstrassCurve κ) (T L Γ : Type) [Field T] [DecidableEq T] [Field L]
    [Algebra κ T] [Algebra κ L] [Algebra T L] [LinearOrderedCommGroupWithZero Γ]
    (p n : ℕ) [Fact p.Prime] [CharP T p] where
  δ : Gal(T/κ)
  τ : Gal(L/κ)
  v : Valuation L Γ
  r : FinalResidue κ v
  Q : (W⁄T).toAffine.Point
  moving : Moving Q
  period : δ^n = 1
  degree : ∀ b : ℕ, powerDegree T p b = (p^b)^n
  over : Extends τ.toRingEquiv δ.toRingEquiv
  motion : Lifts r.toReduction τ.toRingEquiv (RingEquiv.refl κ)
  spans : Spans Q δ n

theorem marking [IsAlgClosed κ] [Countable κ]
    (p s : ℕ) [Fact p.Prime] [CharP κ p] (W : WeierstrassCurve κ) [W.IsElliptic] :
    ∃ (T L Γ : Type) (_ : Field T) (_ : DecidableEq T) (_ : Field L)
        (_ : Algebra κ T) (_ : Algebra κ L) (_ : Algebra T L) (_ : IsScalarTower κ T L)
        (_ : LinearOrderedCommGroupWithZero Γ) (_ : CharP T p),
      Countable T ∧ IsAlgClosed L ∧ Nonempty (Marking W T L Γ p (p^s)) := by
  obtain ⟨x,y,hxy,hs⟩ := simple_exists W
  let R := Affine.Point.some x y (Affine.equation_iff_nonsingular.mp hxy)
  have he : Simple W R.xCoord R.yCoord := by
    rw [show R = _ from rfl,xCoord_some,yCoord_some];exact hs
  obtain ⟨D,L,Γ,_,_,_,_,_,_,_,_,_,hc,hd,⟨H⟩⟩ := LexField.parameters (p:=p) s R.xCoord
  let _ := hc
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed D
  let _ : DecidableEq L := Classical.decEq _
  obtain ⟨E,σ,_,Q,hf,hσ,hσ',hm,hsp⟩ := seed_hull
    (pow_pos (Fact.out : p.Prime).pos s) R (some_ne_zero _) he H
  let _ := charP_of_injective_algebraMap (algebraMap D E).injective p
  exact ⟨E,L,Γ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ⟨σ,H.τ,H.w,H.r,Q,hm,hσ,fun b => (powerDegree_finite D E p b).trans (hd b),
      hσ',H.motion,hsp⟩⟩

namespace Marking
variable (H : Marking W T L Γ p n)

def point (P : W.toAffine.Point) (i : Fin n) : (W⁄T).toAffine.Point := mark P H.δ H.Q i.val

omit [DecidableEq L] [IsScalarTower κ T L] in
theorem point_moving (P : W.toAffine.Point) (i : Fin n) : Moving (H.point P i) :=
  moving_mark H.moving _ _ _

theorem reduced (s : Special H.r.toReduction (W⁄L) W)
    (P : W.toAffine.Point) (i : Fin n) :
    s.hom (change (IsScalarTower.toAlgHom κ T L) (H.point P i)) =
      s.hom (change (IsScalarTower.toAlgHom κ T L) H.Q) + i.val • P := by
  have h := commute (IsScalarTower.toAlgHom κ T L) (H.δ^i.val) (H.τ^i.val)
    (pow_ext H.over _) H.Q
  rw [point,mark,map_add,← h,map_add,invariant_pow s H.motion,map_nsmul,change_base,
    map_nsmul,s.constant]

omit [DecidableEq L] in
theorem injective [W.IsElliptic] (hp : addOrderOf P = n) : Function.Injective (H.point P) := by
  classical
  obtain ⟨s⟩ := (constant_good H.r W).special
  intro i j he
  have e := H.reduced s P i
  rw [he,H.reduced] at e
  apply Fin.ext
  exact nsmul_injOn_Iio_addOrderOf (x:=P) (show i.val < _ by rw [hp];exact i.isLt)
    (show j.val < _ by rw [hp];exact j.isLt) (add_left_cancel e.symm)

end Marking
end AWC.Ell
