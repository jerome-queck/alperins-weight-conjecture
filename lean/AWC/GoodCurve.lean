-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PointReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-! # Good reduction in fixed coordinates on both curves -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

open Affine.Point
variable [DecidableEq K] [DecidableEq S]
    {R : Type*} [CommRing R] {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {W : WeierstrassCurve R} {f : K →+* S} {i : R →+* K} {j : R →+* S}

omit [DecidableEq K] in
@[simp] theorem pt_x [W.IsElliptic] (g : R →+* K) {x y : R} (e : W.toAffine.Equation x y) :
    (pt g e).xCoord = g x := xCoord_some _

omit [DecidableEq K] in
@[simp] theorem pt_y [W.IsElliptic] (g : R →+* K) {x y : R} (e : W.toAffine.Equation x y) :
    (pt g e).yCoord = g y := yCoord_some _

def Good (r : Reduction v S) (A : WeierstrassCurve K) (B : WeierstrassCurve S) : Prop :=
  ∃ W : WeierstrassCurve v.valuationSubring, W.IsElliptic ∧
    W.map v.valuationSubring.subtype = A ∧ W.map r.hom = B

structure Special (r : Reduction v S) (A : WeierstrassCurve K) (B : WeierstrassCurve S)
    extends A.toAffine.Point →+ B.toAffine.Point where
  nz : ∀ P, toFun P ≠ 0 ↔ P ≠ 0 ∧ v P.xCoord ≤ 1
  coords : ∀ P, toFun P ≠ 0 → v P.yCoord ≤ 1 ∧
    (toFun P).xCoord = r.red P.xCoord ∧ (toFun P).yCoord = r.red P.yCoord

variable {r}
theorem Good.special (h : Good r A B) : Nonempty (Special r A B) := by
  obtain ⟨U,hU,rfl,rfl⟩ := h
  refine ⟨{ red r U with nz := ?_, coords := ?_ }⟩
  · intro P
    constructor
    · intro he
      obtain ⟨x,y,e,rfl⟩ := integral_pt P he
      exact ⟨pt_ne_zero _ e,by rw [pt_x]; exact x.property⟩
    rintro ⟨hn,hx⟩
    obtain ⟨a,b,e,rfl⟩ := exists_eq_some_of_ne_zero hn
    rw [xCoord_some] at hx
    let _ : WeierstrassCurve.IsIntegral v.valuationSubring (U.map v.valuationSubring.subtype) :=
      ⟨U,rfl⟩
    have hy := Affine.valuation_y_le_one_of_valuation_x_le_one v e.left hx
    let x : v.valuationSubring := ⟨a,hx⟩
    let y : v.valuationSubring := ⟨b,hy⟩
    have he := (U.toAffine.map_equation v.valuationSubring.subtype_injective x y).mp e.left
    change red r U (pt _ he) ≠ 0
    rw [red_pt]
    exact pt_ne_zero _ he
  · intro P he
    obtain ⟨x,y,e,rfl⟩ := integral_pt P he
    simp only [AddMonoidHom.toFun_eq_coe,red_pt,pt_x,pt_y]
    exact ⟨y.property,rfl,rfl⟩

theorem Good.lift (h : Good r A B) (hv : Spherical v) (Q : B.toAffine.Point) (hn : Q ≠ 0)
    (hs : Simple B Q.xCoord Q.yCoord) (s : Special r A B) :
    ∃ P, s.toAddMonoidHom P = Q := by
  obtain ⟨U,hU,rfl,rfl⟩ := h
  obtain ⟨x,hx⟩ := r.hom_surjective Q.xCoord
  have he := (nonsingular_coords hn).left
  rw [← hx] at hs he
  obtain ⟨y,hy,hy'⟩ := lift_simple r hv x he hs
  let P := pt v.valuationSubring.subtype hy
  have hz := (s.nz P).mpr ⟨pt_ne_zero _ _,by rw [show P = _ from rfl,pt_x]; exact x.property⟩
  have hc := s.coords P hz
  simp only [P,pt_x,pt_y] at hc
  exact ⟨P,eq_of_coords hz hn (hc.2.1.trans hx) (hc.2.2.trans hy')⟩

theorem Good.lift_x [IsAlgClosed K] (h : Good r A B) (Q : B.toAffine.Point) (hn : Q ≠ 0)
    (s : Special r A B) (x : K) (hx : v x ≤ 1) (he : r.red x = Q.xCoord) :
    ∃ P, s.toAddMonoidHom P = Q ∧ P.xCoord = x := by
  obtain ⟨U,hU,rfl,rfl⟩ := h
  have heq := (nonsingular_coords hn).left
  rw [← he] at heq
  obtain ⟨y,hy,hy'⟩ := lift_y r (W:=U) ⟨x,hx⟩ heq
  let P := pt v.valuationSubring.subtype hy
  have hz := (s.nz P).mpr ⟨pt_ne_zero _ _,by rw [show P = _ from rfl,pt_x]; exact hx⟩
  have hc := s.coords P hz
  simp only [P,pt_x,pt_y] at hc
  exact ⟨P,eq_of_coords hz hn (hc.2.1.trans he) (hc.2.2.trans hy'),pt_x _ _⟩

end AWC.Ell
