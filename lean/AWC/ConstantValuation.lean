module

public import AWC.ConstantReduction
public import AWC.IndexDivisor

/-! # Specialising points of a constant curve at an arbitrary place -/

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
  exact ⟨{ g with commutes' := he },hs,hg⟩

end AWC.Ell
