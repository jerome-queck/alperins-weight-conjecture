-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.EllipticAction
public import AWC.LastReduction

/-! # Specialisation over constant extensions -/

@[expose] public section
noncomputable section
namespace AWC.Ell

section
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

open Affine.Point (eq_of_coords)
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

end

/-! ## Specialising points of a constant curve at an arbitrary place -/

open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (eq_of_coords)
open scoped WeierstrassCurve
variable {κ T L : Type*} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}
    {r : Reduction v T}

omit [DecidableEq κ] [DecidableEq T] [DecidableEq L] in
theorem good_constant [W.IsElliptic] (hb : ∀ c, v (algebraMap κ L c) ≤ 1)
    (he : ∀ c, r.red (algebraMap κ L c) = algebraMap κ T c) :
    Good r (W⁄L) (W⁄T) := by
  let f := (algebraMap κ L).codRestrict v.valuationSubring.toSubring hb
  have h : r.hom.comp f = algebraMap κ T := RingHom.ext he
  refine ⟨W.map f,inferInstance,?_,?_⟩
  · rw [WeierstrassCurve.map_map];rfl
  · rw [WeierstrassCurve.map_map,h];rfl

theorem Special.map_const (s : Special r (W⁄L) (W⁄T)) (hb : ∀ c, v (algebraMap κ L c) ≤ 1)
    (he : ∀ c, r.red (algebraMap κ L c) = algebraMap κ T c)
    (P : W.toAffine.Point) : s.hom (base L P) = base T P := by
  by_cases hn : P = 0
  · rw [hn,map_zero,map_zero,map_zero]
  have hp := s.nonzero.mpr ⟨(base_ne (L:=L)).mpr hn,by rw [base_x];exact hb _⟩
  apply eq_of_coords hp (base_ne.mpr hn)
  · rw [(s.info hp).2.1,base_x,base_x,he]
  · rw [(s.info hp).2.2,base_y,base_y,he]

open TauCeti
variable {S E : Type} [Field S] [Field E] [Algebra S E]
  [Algebra κ S] [Algebra κ E] [IsScalarTower κ S E]

def onRing (O : ValuationSubring E) (u : Valuation E Γ) (h : O = u.valuationSubring) :
    Reduction u (IsLocalRing.ResidueField O) := by
  subst O; exact Reduction.canonical u

theorem onRing_apply (O : ValuationSubring E) (u : Valuation E Γ) (h : O = u.valuationSubring)
    (x : O) : (onRing O u h).red x.val = IsLocalRing.residue O x := by
  subst O
  exact dite_eq_left (show u x.val ≤ 1 from x.property)

def atPlace (Q : Place S E) : Reduction Q.valuation Q.ResidueField :=
  onRing Q.integers Q.valuation Q.integers_def

theorem atPlace_const (Q : Place S E) (c : S) :
    (atPlace Q).red (algebraMap S E c) = algebraMap S Q.ResidueField c := by
  rw [Q.algebraMap_residueField]
  exact (congrArg (atPlace Q).red (Q.coe_algebraMap_constants c).symm).trans
    (onRing_apply Q.integers Q.valuation Q.integers_def _)

variable {ρ : Gal(E/κ)} {σ : Gal(S/κ)}
omit [DecidableEq κ] [IsScalarTower κ S E] in
theorem place_motion (Q : Place S E) [Algebra κ Q.ResidueField]
    [IsScalarTower κ S Q.ResidueField] (hρ : Extends ρ.toRingEquiv σ.toRingEquiv)
    (h : FixesPlace ρ.toRingEquiv Q) :
    ∃ d : Gal(Q.ResidueField/κ), Extends d.toRingEquiv σ.toRingEquiv ∧
      Lifts (atPlace Q) ρ.toRingEquiv d.toRingEquiv := by
  obtain ⟨g,hg⟩ := reduce_motion (atPlace Q) ρ.toRingEquiv h
  have hs : Extends g σ.toRingEquiv := by
    intro c
    rw [← atPlace_const,hg.red _ (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers c)),hρ,atPlace_const]
  have he (c : κ) : g (algebraMap κ Q.ResidueField c) = algebraMap κ Q.ResidueField c := by
    rw [IsScalarTower.algebraMap_apply κ S Q.ResidueField,hs]
    exact congrArg _ (σ.commutes _)
  exact ⟨AlgEquiv.ofCommutes g he,hs,hg⟩

end AWC.Ell
