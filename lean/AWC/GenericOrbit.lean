module

public import AWC.CurveMotion
public import AWC.PlacePeriods

/-! # The equation of semilinear translation at the generic point -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T] 
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

open Affine.Point (xCoord_some yCoord_some some_ne_zero eq_of_coords zero_def)
variable {E : Type} [Field E] [Algebra T E] [Algebra κ E] [IsScalarTower κ T E]
    [DecidableEq E]

omit [DecidableEq κ] [DecidableEq T] [DecidableEq E] [W.IsElliptic] in
theorem tower_eq (W : WeierstrassCurve κ) :
    ((W⁄T)⁄E).map (RingHom.id E) = W⁄E := by
  rw [WeierstrassCurve.map_id]
  exact W.map_baseChange (IsScalarTower.toAlgHom κ T E)

abbrev flatten (W : WeierstrassCurve κ) (T E : Type) [Field T] [Field E]
    [DecidableEq E] [Algebra κ T] [Algebra T E] [Algebra κ E] [IsScalarTower κ T E] :
    ((W⁄T)⁄E).toAffine.Point →+ (W⁄E).toAffine.Point :=
  transport (f:=RingHom.id E) (tower_eq W)

omit [W.IsElliptic] in
theorem flatten_base (P : W.toAffine.Point) :
    flatten W T E (Affine.Point.baseChange T E
      (Affine.Point.equivBaseChangeSelf (W⁄T).toAffine (base T P))) = base E P := by
  have he : Affine.Point.baseChange T E
      (Affine.Point.equivBaseChangeSelf (W⁄T).toAffine (base T P)) = base E (base T P) := by
    generalize base T P = Q
    rcases Q with _ | ⟨x,y,h⟩
    · rw [← zero_def,map_zero,map_zero,map_zero]
    rw [Affine.Point.equivBaseChangeSelf_some,Affine.Point.baseChange,Affine.Point.map_some]
    exact (transport_some _ h _ rfl rfl).symm
  rw [he]
  have hx : flatten W T E (base E (base T P)) =
      transport (f:=algebraMap T E) (W.map_baseChange (IsScalarTower.toAlgHom κ T E)) (base T P) :=
    transport_comp _ _ _ rfl _
  rw [hx]
  exact transport_comp _ _ _ (IsScalarTower.algebraMap_eq κ T E).symm P

attribute [local instance 2000] Algebra.toSMul

variable [Algebra κ (FF W T)] [IsScalarTower κ T (FF W T)]

def generic (W : WeierstrassCurve κ) [W.IsElliptic] (T : Type) [Field T] [Algebra κ T]
    [DecidableEq T] [Algebra κ (FF W T)] [IsScalarTower κ T (FF W T)] :
    (W⁄(FF W T)).toAffine.Point :=
  flatten W T (FF W T) (W⁄T).toAffine.genericPoint

omit [DecidableEq κ] in
theorem generic_ne : generic W T ≠ 0 := by
  rw [generic,flatten,transport_ne,Affine.genericPoint_eq_some]
  exact some_ne_zero _

omit [DecidableEq κ] in
theorem generic_x : (generic W T).xCoord = (W⁄T).toAffine.genericX := by
  rw [generic,flatten,transport_x,RingHom.id_apply,Affine.xCoord_genericPoint]

omit [DecidableEq κ] in
theorem generic_y : (generic W T).yCoord = (W⁄T).toAffine.genericY := by
  rw [generic,flatten,transport_y,RingHom.id_apply,Affine.yCoord_genericPoint]

def liftShift (δ : Gal(T/κ)) (P : W.toAffine.Point) : Gal(FF W T/κ) :=
  { shift δ P with
    commutes' := fun c => by
      change shift δ P (algebraMap κ _ c) = _
      rw [IsScalarTower.algebraMap_apply κ T (FF W T),shift_over]
      exact congrArg _ (δ.commutes _) }

theorem generic_shift (δ : Gal(T/κ)) (P : W.toAffine.Point) :
    act (liftShift δ P) (generic W T) = generic W T - base (FF W T) P := by
  have h : act (liftShift δ P) (generic W T) =
      flatten W T (FF W T) (Affine.Point.map (tr T P).toAlgHom (W⁄T).toAffine.genericPoint) := by
    have hn : (W⁄T).toAffine.genericPoint ≠ 0 := by rw [Affine.genericPoint_eq_some]; exact some_ne_zero _
    apply eq_of_coords ((change_ne _).mpr generic_ne)
      ((transport_ne _).mpr ((map_ne_zero_iff _ (Affine.Point.map_injective _)).mpr hn))
    · rw [change_x,generic_x,transport_x,RingHom.id_apply,Affine.Point.xCoord_map,Affine.xCoord_genericPoint]
      change shift δ P _ = _
      rw [shift,RingAut.mul_apply,W.functionFieldGaloisAction_genericX]
      rfl
    · rw [change_y,generic_y,transport_y,RingHom.id_apply,Affine.Point.yCoord_map,Affine.yCoord_genericPoint]
      change shift δ P _ = _
      rw [shift,RingAut.mul_apply,W.functionFieldGaloisAction_genericY]
      rfl
  rw [h,tr,Affine.map_translation_genericPoint,
    Affine.translatedGenericPoint_def,map_add,map_neg,map_neg,map_neg,flatten_base]
  rfl

end AWC.Ell
