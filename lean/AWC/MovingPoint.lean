module

public import AWC.ConstantReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant

/-! # A nonconstant point remains nonconstant and simple under translation by constants -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (xCoord_some yCoord_some nonsingular_coords some_coords eq_of_coords
  eq_or_eq_neg_of_xCoord_eq some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable {κ T L : Type*} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

def Moving (Q : (W⁄T).toAffine.Point) : Prop := ∀ P, Q ≠ base T P

theorem Moving.ne (h : Moving Q) : Q ≠ 0 := (map_zero (base T (A:=W)) ▸ h 0)

theorem Moving.plus (h : Moving Q) (P : W.toAffine.Point) : Moving (Q + base T P) := by
  intro R he
  apply h (R-P)
  rw [map_sub,← he,add_sub_cancel_right]

theorem Moving.act (h : Moving Q) (δ : Gal(T/κ)) : Moving (Ell.act δ Q) := by
  intro P he
  apply h P
  exact change_inj δ.toAlgHom (he.trans (act_base δ P).symm)

theorem Moving.x [IsAlgClosed κ] [W.IsElliptic] (h : Moving Q) (a : κ) :
    Q.xCoord ≠ algebraMap κ T a := by
  intro he
  obtain ⟨b,hb⟩ := W.toAffine.exists_point_on_curve a
  let P : W.toAffine.Point := .some _ _ (Affine.equation_iff_nonsingular.mp hb)
  have hn : base T P ≠ 0 := base_ne.mpr (some_ne_zero _)
  have hx : Q.xCoord = (base T P).xCoord := by rw [base_x,show P = _ from rfl,xCoord_some,he]
  rcases eq_or_eq_neg_of_xCoord_eq h.ne hn hx with hh | hh
  · exact h P hh
  · exact h (-P) (hh.trans (map_neg _ _).symm)

theorem Moving.simple [IsAlgClosed κ] [W.IsElliptic] (h : Moving Q) :
    Simple (W⁄T) Q.xCoord Q.yCoord := by
  have hn : W.Ψ₂Sq ≠ 0 := by
    rw [← ΨSq_two]
    exact ΨSq_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero two_ne_zero
  intro he
  have hz : (W.Ψ₂Sq.map (algebraMap κ T)).IsRoot Q.xCoord := by
    erw [← map_Ψ₂Sq,Polynomial.IsRoot.def,← evalEval_ψ₂_sq _ (nonsingular_coords h.ne).left,
      ψ₂,Affine.evalEval_polynomialY,he,zero_pow two_ne_zero]
  obtain ⟨c,hc⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hn hz
  exact h.x _ hc.symm

def mark (P : W.toAffine.Point) (δ : Gal(T/κ)) (Q : (W⁄T).toAffine.Point) (i : ℕ) :
    (W⁄T).toAffine.Point := act (δ^i) Q + i • base T P

theorem moving_mark (h : Moving Q) (P : W.toAffine.Point) (δ : Gal(T/κ)) (i : ℕ) :
    Moving (mark P δ Q i) := by
  unfold mark
  rw [← map_nsmul]
  exact (h.act _).plus _

theorem mark_succ (P : W.toAffine.Point) (δ : Gal(T/κ)) (Q : (W⁄T).toAffine.Point) (i : ℕ) :
    mark P δ Q (i+1) = act δ (mark P δ Q i) + base T P := by
  rw [mark,mark,pow_succ',act_mul,map_add,map_nsmul,act_base,succ_nsmul,add_assoc]

theorem mark_period (hp : addOrderOf P = n) (hd : δ^n = 1) (Q : (W⁄T).toAffine.Point) (i : ℕ) :
    mark P δ Q (i+n) = mark P δ Q i := by
  rw [mark,mark,pow_add,hd,mul_one,add_nsmul,← map_nsmul,← map_nsmul,
    ← hp, addOrderOf_nsmul_eq_zero,map_zero,add_zero]

end AWC.Ell
