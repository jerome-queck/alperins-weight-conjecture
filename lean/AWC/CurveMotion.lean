module

public import AWC.MovingPoint
public import AWC.IndexDivisor
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Place
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Separating

/-! # A semilinear translation on the function field and the places of a constant elliptic curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T] 
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

abbrev FF (W : WeierstrassCurve κ) (T : Type) [Field T] [Algebra κ T] :=
  (W⁄T).toAffine.FunctionField

abbrev place {K : Type} [Field K] {A : WeierstrassCurve K} [A.IsElliptic] (Q : A.toAffine.Point) :
    Place K A.toAffine.FunctionField := (A.toAffine.pointEquivDegreeOnePlace Q).val

theorem place_inj {K : Type} [Field K] {A : WeierstrassCurve K} [A.IsElliptic] :
    Function.Injective (place (A:=A)) :=
  fun _ _ h => A.toAffine.pointEquivDegreeOnePlace.injective (Subtype.ext h)

def tr (T : Type) [Field T] [DecidableEq T] [Algebra κ T] (P : W.toAffine.Point) :
    Gal(FF W T/T) :=
  (W⁄T).toAffine.translation (Affine.Point.equivBaseChangeSelf _ (-base T P))

def shift (δ : Gal(T/κ)) (P : W.toAffine.Point) : FF W T ≃+* FF W T :=
  (tr T P).toRingEquiv * W.functionFieldGaloisAction δ

theorem shift_over (δ : Gal(T/κ)) (P : W.toAffine.Point) :
    Extends (shift δ P) δ.toRingEquiv := by
  intro c
  rw [shift,RingAut.mul_apply,W.functionFieldGaloisAction_algebraMap]
  exact (tr T P).commutes _

theorem shift_place (δ : Gal(T/κ)) (P : W.toAffine.Point) (Q : (W⁄T).toAffine.Point) :
    Place.equivOfRingEquiv δ.toRingEquiv (shift δ P) (shift_over δ P) (place Q) =
      place (act δ Q + base T P) := by
  have he : Place.equivOfRingEquiv δ.toRingEquiv (shift δ P) (shift_over δ P) (place Q) =
      tr T P • (W.placeGaloisAction δ (place Q)) := by
    ext z
    rw [Place.valuation_equivOfRingEquiv,Place.valuation_smul,W.placeGaloisAction_valuation]
    rfl
  rw [he,tr,place,W.placeGaloisAction_pointEquivDegreeOnePlace,
    Affine.translation_smul_pointEquivDegreeOnePlace,sub_neg_eq_add,W.pointGaloisAction_apply]

theorem tr_commute (δ : Gal(T/κ)) (P : W.toAffine.Point) :
    Commute (tr T P).toRingEquiv (W.functionFieldGaloisAction δ) := by
  apply RingEquiv.ext
  intro z
  rw [RingAut.mul_apply,RingAut.mul_apply]
  have h := W.functionFieldGaloisAction_translation δ (-base T P) z
  have hh : Multiplicative.toAdd (W.pointGaloisAction δ) (-base T P) = -base T P := by
    rw [W.pointGaloisAction_apply]
    exact (map_neg (act δ) (base T P)).trans (congrArg Neg.neg (act_base δ P))
  rw [hh] at h
  exact h.symm

theorem tr_pow (P : W.toAffine.Point) (i : ℕ) : (tr T P).toRingEquiv^i = (tr T (i • P)).toRingEquiv := by
  induction i with
  | zero => rw [pow_zero,zero_smul,tr,map_zero,neg_zero,map_zero,Affine.translation_zero];rfl
  | succ i ih =>
    rw [pow_succ',ih,succ_nsmul,tr,tr,tr,map_add,neg_add,map_add,Affine.translation_add]
    rfl

theorem shift_pow (δ : Gal(T/κ)) (P : W.toAffine.Point) (i : ℕ) :
    (shift δ P)^i = shift (δ^i) (i • P) := by
  rw [shift,(tr_commute _ _).mul_pow,tr_pow,← map_pow,shift]

theorem shift_finite (hδ : IsOfFinOrder δ) (hn : 0 < n) (hp : addOrderOf P = n) :
    IsOfFinOrder (shift δ P) := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hδ
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m*n,mul_pos hm hn,?_⟩
  rw [shift_pow,pow_mul,he,one_pow,shift,map_one,mul_one,mul_smul,← hp,addOrderOf_nsmul_eq_zero,
    smul_zero,tr,map_zero,neg_zero,map_zero,Affine.translation_zero]
  rfl

end AWC.Ell
