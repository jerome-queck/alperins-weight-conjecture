module

public import AWC.MovingPoint
public import AWC.OrbitHull

/-! # Coordinates of the translated marks still generate their field -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (xCoord_some yCoord_some nonsingular_coords some_coords eq_of_coords
  eq_or_eq_neg_of_xCoord_eq some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

def Spans (Q : (W⁄T).toAffine.Point) (δ : Gal(T/κ)) (n : ℕ) : Prop :=
  ∀ B : Subfield T, (∀ c, algebraMap κ T c ∈ B) →
    (∀ i : Fin n, (δ^i.val) Q.xCoord ∈ B ∧ (δ^i.val) Q.yCoord ∈ B) → ∀ x, x ∈ B

theorem descends {B : Subfield T} (hc : ∀ c, algebraMap κ T c ∈ B)
    (hx : Q.xCoord ∈ B) (hy : Q.yCoord ∈ B) (P : W.toAffine.Point) :
    (Q - base T P).xCoord ∈ B ∧ (Q - base T P).yCoord ∈ B := by
  classical
  let E := B.toIntermediateField hc
  obtain ⟨R,rfl⟩ := (Affine.Point.exists_map_eq_iff Q E.val).mpr
    ⟨⟨⟨_,hx⟩,rfl⟩,⟨⟨_,hy⟩,rfl⟩⟩
  change (change E.val R - base T P).xCoord ∈ B ∧ (change E.val R - base T P).yCoord ∈ B
  rw [← change_base E.val P,← map_sub,change_x,change_y]
  exact ⟨Subtype.property _,Subtype.property _⟩

theorem Spans.marks (h : Spans Q δ n) (P : W.toAffine.Point)
    (B : Subfield T) (hc : ∀ c, algebraMap κ T c ∈ B)
    (hm : ∀ i : Fin n, (mark P δ Q i.val).xCoord ∈ B ∧ (mark P δ Q i.val).yCoord ∈ B) :
    ∀ x, x ∈ B := by
  apply h B hc
  intro i
  have he := descends hc (hm i).1 (hm i).2 (i.val • P)
  rw [mark,map_nsmul,add_sub_cancel_right,act_x,act_y] at he
  exact he

variable {D Γ : Type} [Field D] [Algebra κ D] [Algebra D L] [IsScalarTower κ D L]
    [LinearOrderedCommGroupWithZero Γ] {a : κ}

omit [DecidableEq κ] [DecidableEq L] in
theorem spans_of_hull (H : LexField.Parameters κ D L Γ a n)
    {E : IntermediateField D L} {σ : Gal(E/κ)}
    (hσ : Extends H.τ.toRingEquiv σ.toRingEquiv)
    {Q : (W⁄E).toAffine.Point}
    (hx : algebraMap E L Q.xCoord = algebraMap D L H.z)
    (hfull : ∀ B : Subfield L, (∀ d, algebraMap D L d ∈ B) →
        (∀ i : Fin n, (H.τ^i.val) (algebraMap E L Q.yCoord) ∈ B) → E.toSubfield ≤ B) :
    Spans Q σ n := by
  intro B hc ho x
  let C := B.map (algebraMap E L)
  have hm : E.toSubfield ≤ C := by
    apply hfull
    · exact H.spans (C.comap (algebraMap D L))
        (fun c => by
          rw [Subfield.mem_comap,← IsScalarTower.algebraMap_apply κ D L,
            IsScalarTower.algebraMap_apply κ E L]
          exact ⟨_,hc c,rfl⟩)
        (fun i => by
          rw [Subfield.mem_comap,← pow_ext H.over,← hx,pow_ext hσ]
          exact ⟨_,(ho i).1,rfl⟩)
    · intro i
      rw [pow_ext hσ]
      exact ⟨_,(ho i).2,rfl⟩
  obtain ⟨t,ht,he⟩ := Subfield.mem_map.mp (hm x.property)
  have h : t = x := (algebraMap E L).injective he
  exact h ▸ ht

end AWC.Ell
