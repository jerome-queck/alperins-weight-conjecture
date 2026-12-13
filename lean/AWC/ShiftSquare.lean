module

public import AWC.ConstantSquare
public import AWC.OrbitMarks

/-! # Commutativity of a semilinear translation with a change of constants -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K R : Type} [Field F] [Field K] [Field R] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] [DecidableEq R]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)} {σ : Gal(R/F)}
    {P : A.toAffine.Point} {n j p b : ℕ} {X : (A⁄K).toAffine.Point}

variable [Algebra (FF A K) (FF A R)]

def Canonical (A : WeierstrassCurve F) (K R : Type) [Field K] [Field R] [Algebra F K]
    [Algebra K R] [Algebra F R] [IsScalarTower F K R] [Algebra (FF A K) (FF A R)] : Prop :=
  algebraMap (FF A K) (FF A R) =
    changeField (K:=K) (R:=R) (A.map_baseChange (IsScalarTower.toAlgHom F K R))

omit [DecidableEq F] [DecidableEq K] [DecidableEq R] [A.IsElliptic] in
theorem Canonical.x (h : Canonical A K R) :
    algebraMap (FF A K) (FF A R) (A⁄K).toAffine.genericX = (A⁄R).toAffine.genericX := by
  rw [h]
  exact changeField_x _

omit [DecidableEq F] [DecidableEq K] [DecidableEq R] [A.IsElliptic] in
theorem Canonical.y (h : Canonical A K R) :
    algebraMap (FF A K) (FF A R) (A⁄K).toAffine.genericY = (A⁄R).toAffine.genericY := by
  rw [h]
  exact changeField_y _

variable [Algebra K (FF A R)] [IsScalarTower K R (FF A R)]
    [IsScalarTower K (FF A K) (FF A R)]

theorem Canonical.shift (h : Canonical A K R)
    (hs : Extends σ.toRingEquiv β.toRingEquiv) (P : A.toAffine.Point) :
    Extends (Ell.shift σ P) (Ell.shift β P) := by
  let _ := fieldAlgebra A K
  let _ := fieldAlgebra A R
  let _ : IsScalarTower F K (FF A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower F R (FF A R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower F (FF A K) (FF A R) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply F R (FF A R),IsScalarTower.algebraMap_apply F K R,
      IsScalarTower.algebraMap_apply F K (FF A K),h]
    exact (changeField_const _ _).symm
  let f := IsScalarTower.toAlgHom F (FF A K) (FF A R)
  have hq : change f (generic A K) = generic A R := by
    apply Affine.Point.eq_of_coords ((change_ne _).mpr generic_ne) generic_ne
    · rw [change_x,generic_x,generic_x]
      exact h.x
    · rw [change_y,generic_y,generic_y]
      exact h.y
  have he : act (liftShift σ P) (generic A R) = change f (act (liftShift β P) (generic A K)) := by
    rw [generic_shift,generic_shift,map_sub,hq,change_base]
  have hw : (Ell.shift σ P).toRingHom.comp (algebraMap (FF A K) (FF A R)) =
      (algebraMap (FF A K) (FF A R)).comp (Ell.shift β P).toRingHom := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · change Ell.shift σ P _ = algebraMap (FF A K) (FF A R) (Ell.shift β P _)
      rw [← IsScalarTower.algebraMap_apply,shift_over,← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply K R (FF A R),shift_over,hs,← IsScalarTower.algebraMap_apply]
    · rw [RingHom.comp_apply,h.x]
      have hg := congrArg Affine.Point.xCoord he
      rw [act_x,generic_x,change_x,act_x,generic_x] at hg
      exact hg
    · rw [RingHom.comp_apply,h.y]
      have hg := congrArg Affine.Point.yCoord he
      rw [act_y,generic_y,change_y,act_y,generic_y] at hg
      exact hg
  exact fun x => DFunLike.congr_fun hw x

end AWC.Ell
