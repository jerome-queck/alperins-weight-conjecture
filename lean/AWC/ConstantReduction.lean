module

public import AWC.EllipticAction
public import AWC.LastReduction

/-! # Specialisation over constant extensions -/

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

variable {L T : Type*} [Field L] [Field T] [Algebra K L] [Algebra S T]
    {w : Valuation L Γ} {q : Reduction w T}

omit [DecidableEq K] [DecidableEq S] in
theorem Good.extend (h : Good r A B) (P : Prolongation r q) :
    Good q (A⁄L) (B⁄T) := by
  obtain ⟨U,hU,rfl,rfl⟩ := h
  refine ⟨U.map P.inclusion,inferInstance,?_,?_⟩
  · rw [WeierstrassCurve.map_map,P.incl_val,← WeierstrassCurve.map_map]
    rfl
  · rw [WeierstrassCurve.map_map,P.incl_res,← WeierstrassCurve.map_map]
    rfl

variable [DecidableEq L] [DecidableEq T]

theorem Special.extend (s : Special r A B) (s' : Special q (A⁄L) (B⁄T))
    (H : Prolongation r q) (P : A.toAffine.Point) : s'.hom (base L P) = base T (s.hom P) :=
  s.natural s' (u:=algebraMap K L) (t:=algebraMap S T) rfl rfl H.over
    (fun x hx => (H.restrict x hx).symm) P

omit [DecidableEq K] [DecidableEq S] in
theorem Special.act (s : Special q (A⁄L) (B⁄T)) {β : Gal(L/K)} {δ : Gal(T/S)}
    (h : Lifts q β.toRingEquiv δ.toRingEquiv) (P : (A⁄L).toAffine.Point) :
    s.hom (Ell.act β P) = Ell.act δ (s.hom P) := by
  unfold Ell.act
  rw [change_transport,change_transport]
  exact s.natural s _ _ h.val h.red P

variable {a : FinalResidue K w}

omit [DecidableEq K] [DecidableEq L] in
theorem constant_good (a : FinalResidue K w) (A : WeierstrassCurve K) [A.IsElliptic] :
    Good a.toReduction (A⁄L) A := by
  let i := (algebraMap K L).codRestrict w.valuationSubring.toSubring a.bound
  have he : a.toReduction.hom.comp i = RingHom.id K := RingHom.ext a.constants
  refine ⟨A.map i,inferInstance,?_,?_⟩
  · rw [WeierstrassCurve.map_map];rfl
  · rw [WeierstrassCurve.map_map,he,WeierstrassCurve.map_id]

theorem Special.constant (s : Special a.toReduction (A⁄L) A) (P : A.toAffine.Point) :
    s.hom (base L P) = P := by
  by_cases hn : P = 0
  · rw [hn,map_zero,map_zero]
  have he := s.nonzero.mpr ⟨(base_ne (L:=L)).mpr hn,by rw [base_x];exact a.bound _⟩
  have hc := s.info he
  apply eq_of_coords he hn
  · rw [hc.2.1,base_x];exact a.constants _
  · rw [hc.2.2,base_y];exact a.constants _

theorem Special.invariant (s : Special a.toReduction (A⁄L) A) {τ : Gal(L/K)}
    (h : Lifts a.toReduction τ.toRingEquiv (RingEquiv.refl K)) (P : (A⁄L).toAffine.Point) :
    s.hom (Ell.act τ P) = s.hom P := by
  have ht : A.map (RingHom.id K) = A := A.map_id
  have he : transport ht (s.hom P) = s.hom P := by
    generalize s.hom P = Q
    cases Q with
    | zero => exact map_zero _
    | some x y e => exact transport_some ht e e rfl rfl
  unfold Ell.act
  rw [change_transport,← he]
  exact s.natural s (u:=τ.toAlgHom.toRingHom) (A.map_baseChange τ.toAlgHom) ht h.val h.red P

end AWC.Ell
