module

public import AWC.ReductionMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois

/-! # Transport of a point over a constant curve -/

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

variable {L T : Type*} [Field L] [Field T] [DecidableEq L] [DecidableEq T] 
    [Algebra K L] [Algebra K T] {P : A.toAffine.Point}

abbrev base (L : Type*) [Field L] [DecidableEq L] [Algebra K L] {A : WeierstrassCurve K} :
    A.toAffine.Point →+ (A⁄L).toAffine.Point :=
  transport (f:=algebraMap K L) rfl

theorem base_inj : Function.Injective (base (A:=A) L) := transport_injective _

@[simp] theorem base_ne : base L P ≠ 0 ↔ P ≠ 0 := transport_ne _

@[simp] theorem base_x (P : A.toAffine.Point) : (base L P).xCoord = algebraMap K L P.xCoord :=
  transport_x _ _

@[simp] theorem base_y (P : A.toAffine.Point) : (base L P).yCoord = algebraMap K L P.yCoord :=
  transport_y _ _

abbrev change (f : L →ₐ[K] T) {A : WeierstrassCurve K} :
    (A⁄L).toAffine.Point →+ (A⁄T).toAffine.Point := Affine.Point.map f

omit [DecidableEq K] in
theorem change_transport (f : L →ₐ[K] T) (Q : (A⁄L).toAffine.Point) :
    change f Q = transport (f:=f.toRingHom) (A.map_baseChange f) Q := by
  rcases Q with _ | ⟨x,y,e⟩
  · rw [← zero_def,map_zero,map_zero]
  exact (transport_some _ e ((A.toAffine.baseChange_nonsingular f.injective x y).mpr e) rfl rfl).symm

omit [DecidableEq K] in
theorem change_inj (f : L →ₐ[K] T) : Function.Injective (change (A:=A) f) :=
  Affine.Point.map_injective _

omit [DecidableEq K] in
@[simp] theorem change_ne (f : L →ₐ[K] T) {Q : (A⁄L).toAffine.Point} :
    change f Q ≠ 0 ↔ Q ≠ 0 := map_ne_zero_iff _ (change_inj f)

omit [DecidableEq K] in
@[simp] theorem change_x (f : L →ₐ[K] T) (Q : (A⁄L).toAffine.Point) :
    (change f Q).xCoord = f Q.xCoord := Affine.Point.xCoord_map _ _

omit [DecidableEq K] in
@[simp] theorem change_y (f : L →ₐ[K] T) (Q : (A⁄L).toAffine.Point) :
    (change f Q).yCoord = f Q.yCoord := Affine.Point.yCoord_map _ _

@[simp] theorem change_base (f : L →ₐ[K] T) (P : A.toAffine.Point) :
    change f (base L P) = base T P := by
  rw [change_transport]
  exact transport_comp _ _ _ (RingHom.ext f.commutes) _

abbrev act (σ : Gal(L/K)) {A : WeierstrassCurve K} :
    (A⁄L).toAffine.Point →+ (A⁄L).toAffine.Point := change σ.toAlgHom

omit [DecidableEq K] in
@[simp] theorem act_mul (σ τ : Gal(L/K)) (Q : (A⁄L).toAffine.Point) :
    act (σ*τ) Q = act σ (act τ Q) :=
  (Affine.Point.map_map τ.toAlgHom σ.toAlgHom Q).symm

omit [DecidableEq K] in
@[simp] theorem act_one (Q : (A⁄L).toAffine.Point) :
    act (1 : Gal(L/K)) Q = Q := by cases Q <;> rfl

@[simp] theorem act_base (σ : Gal(L/K)) (P : A.toAffine.Point) :
    act σ (base L P) = base L P := change_base _ _

omit [DecidableEq K] in
theorem act_x (σ : Gal(L/K)) (Q : (A⁄L).toAffine.Point) :
    (act σ Q).xCoord = σ Q.xCoord := change_x _ _

omit [DecidableEq K] in
theorem act_y (σ : Gal(L/K)) (Q : (A⁄L).toAffine.Point) :
    (act σ Q).yCoord = σ Q.yCoord := change_y _ _

omit [DecidableEq K] in
theorem commute (f : L →ₐ[K] T) (σ : Gal(L/K)) (τ : Gal(T/K))
    (h : ∀ x, τ (f x) = f (σ x)) (Q : (A⁄L).toAffine.Point) :
    act τ (change f Q) = change f (act σ Q) := by
  have he : τ.toAlgHom.comp f = f.comp σ.toAlgHom := AlgHom.ext h
  unfold act change
  rw [Affine.Point.map_map,Affine.Point.map_map,he]

end AWC.Ell
