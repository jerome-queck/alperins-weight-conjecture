-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GoodCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic

/-! # Functoriality under extension of the valued field and change of the residue map -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

section
open Affine.Point (yCoord_some yCoord_zero eq_of_coords zero_def yCoord_neg)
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

omit [DecidableEq K] in
theorem eq_or_eq_neg_of_xCoord_eq {P Q : A.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : P.xCoord = Q.xCoord) : P = Q ∨ P = -Q := by
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  rw [← Affine.Point.some_coords hP, ← Affine.Point.some_coords hQ,
    Affine.Point.xRep_some, Affine.Point.xRep_some, h]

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

end

/-! ## Transport of a point over a constant curve -/

open Affine.Point (zero_def)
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
