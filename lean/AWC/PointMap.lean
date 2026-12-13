module

public import AWC.IntegralCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-! # Functoriality of points for compatible maps of coefficients -/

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

def transport (h : A.map f = B) : A.toAffine.Point →+ B.toAffine.Point := by
  subst B
  exact AddMonoidHom.mk' (mapAlong f f.injective) (mapAlong_add f f.injective)

theorem transport_injective (h : A.map f = B) : Function.Injective (transport h) := by
  subst B
  exact mapAlong_injective f f.injective

theorem transport_some (h : A.map f = B) {x y : K} (e : A.toAffine.Nonsingular x y)
    {z t : S} (e' : B.toAffine.Nonsingular z t) (hx : f x = z) (hy : f y = t) :
    transport h (.some x y e) = .some z t e' := by
  subst B z t
  exact mapAlong_some f f.injective e

theorem transport_comp {L : Type*} [Field L] [DecidableEq L] {C : WeierstrassCurve L}
    {g : S →+* L} {u : K →+* L} (h : A.map f = B) (h' : B.map g = C) (h'' : A.map u = C)
    (he : g.comp f = u) (P : A.toAffine.Point) : transport h' (transport h P) = transport h'' P := by
  rcases P with _ | ⟨x,y,e⟩
  · simp [← zero_def]
  have a : B.toAffine.Nonsingular (f x) (f y) := h ▸ (Affine.map_nonsingular _ f.injective x y).mpr e
  have b : C.toAffine.Nonsingular (u x) (u y) := h'' ▸ (Affine.map_nonsingular _ u.injective x y).mpr e
  rw [transport_some h e a rfl rfl, transport_some h'' e b rfl rfl]
  exact transport_some h' a b (DFunLike.congr_fun he x) (DFunLike.congr_fun he y)

def move (W : WeierstrassCurve R) (h : f.comp i = j) :
    (W.map i).toAffine.Point →+ (W.map j).toAffine.Point :=
  transport (f:=f) ((WeierstrassCurve.map_map W i f).trans (congrArg W.map h))

theorem move_inj (W : WeierstrassCurve R) (h : f.comp i = j) : Function.Injective (move W h) :=
  transport_injective _

theorem move_pt [W.IsElliptic] (h : f.comp i = j) {x y : R} (e : W.toAffine.Equation x y) :
    move W h (pt i e) = pt j e :=
  transport_some _ _ _ (DFunLike.congr_fun h x) (DFunLike.congr_fun h y)

end AWC.Ell
