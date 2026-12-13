module

public import AWC.GoodCurve

/-! # Functoriality under extension of the valued field and change of the residue map -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

open Affine.Point (xCoord_some yCoord_some xCoord_zero yCoord_zero
  nonsingular_coords some_coords eq_of_coords eq_or_eq_neg_of_xCoord_eq
  some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable [DecidableEq K] [DecidableEq S]
    {R : Type*} [CommRing R] {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {W : WeierstrassCurve R} {f : K →+* S} {i : R →+* K} {j : R →+* S}

variable {r}

@[simp] theorem transport_x (h : A.map f = B) (P : A.toAffine.Point) :
    (transport h P).xCoord = f P.xCoord := by
  subst B
  exact Affine.Point.xCoord_mapAlong f f.injective P

@[simp] theorem transport_y (h : A.map f = B) (P : A.toAffine.Point) :
    (transport h P).yCoord = f P.yCoord := by
  rcases P with _ | ⟨x,y,e⟩
  · rw [← zero_def,map_zero,yCoord_zero,yCoord_zero,map_zero]
  have a : B.toAffine.Nonsingular (f x) (f y) := h ▸ (Affine.map_nonsingular _ f.injective x y).mpr e
  rw [transport_some h e a rfl rfl,yCoord_some,yCoord_some]

@[simp] theorem transport_ne (h : A.map f = B) {P : A.toAffine.Point} :
    transport h P ≠ 0 ↔ P ≠ 0 := (map_ne_zero_iff _ (transport_injective h))

namespace Special
variable (s : Special r A B)
abbrev hom : A.toAffine.Point →+ B.toAffine.Point := s.toAddMonoidHom

theorem nonzero {P : A.toAffine.Point} : s.hom P ≠ 0 ↔ P ≠ 0 ∧ v P.xCoord ≤ 1 := s.nz P

theorem info {P : A.toAffine.Point} (hn : s.hom P ≠ 0) :
    v P.yCoord ≤ 1 ∧ (s.hom P).xCoord = r.red P.xCoord ∧
      (s.hom P).yCoord = r.red P.yCoord := s.coords P hn

theorem unique {P Q : A.toAffine.Point} (hn : s.hom P ≠ 0)
    (hs : Simple B (s.hom P).xCoord (s.hom P).yCoord)
    (he : s.hom P = s.hom Q) (hx : P.xCoord = Q.xCoord) : P = Q := by
  have hz := (s.nonzero.mp hn).1
  have hz' := (s.nonzero.mp (he ▸ hn : s.hom Q ≠ 0)).1
  rcases eq_or_eq_neg_of_xCoord_eq hz hz' hx with e|e
  · exact e
  have h : s.hom P = -(s.hom P) := by
    calc
      s.hom P = s.hom (-Q) := congrArg _ e
      _ = -(s.hom P) := by rw [map_neg,he]
  have hh := congrArg Affine.Point.yCoord h
  rw [yCoord_neg hn,Affine.negY] at hh
  apply (hs _).elim
  linear_combination hh

variable {L T : Type*} [Field L] [Field T] [DecidableEq L] [DecidableEq T]
    {w : Valuation L Γ} {q : Reduction w T} {U : WeierstrassCurve L} {V : WeierstrassCurve T}
    {u : K →+* L} {t : S →+* T}

theorem natural (s' : Special q U V) (hu : A.map u = U) (ht : B.map t = V)
    (hv : ∀ x, w (u x) = v x) (hr : ∀ x, v x ≤ 1 → t (r.red x) = q.red (u x))
    (P : A.toAffine.Point) : s'.hom (transport hu P) = transport ht (s.hom P) := by
  have h : s'.hom (transport hu P) ≠ 0 ↔ s.hom P ≠ 0 := by
    rw [s'.nonzero,s.nonzero,transport_ne,transport_x,hv]
  by_cases hn : s.hom P ≠ 0
  · have hp := h.mpr hn
    apply eq_of_coords hp ((transport_ne ht).mpr hn)
    · rw [(s'.info hp).2.1,transport_x,transport_x,(s.info hn).2.1,hr _ (s.nonzero.mp hn).2]
    · rw [(s'.info hp).2.2,transport_y,transport_y,(s.info hn).2.2,hr _ (s.info hn).1]
  rw [not_ne_iff.mp (mt h.mp hn),not_ne_iff.mp hn,map_zero]

end Special
end AWC.Ell
