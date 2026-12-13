module

public import AWC.Marking
public import AWC.IndependentBase
public import TauCeti.FieldTheory.Separable.SimpleRoot

/-! # A separable label field for the mixed Hurwitz estimate -/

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

open Polynomial IntermediateField Module
variable {S E : Type} [Field S] [Field E] [Algebra κ E] [Algebra T E] [IsScalarTower κ T E]

omit [DecidableEq κ] [DecidableEq T] in
theorem separable_y (F : IntermediateField κ E) (h : Q ≠ 0)
    (hs : Simple (W⁄T) Q.xCoord Q.yCoord) (hx : algebraMap T E Q.xCoord ∈ F) :
    IsSeparable F (algebraMap T E Q.yCoord) := by
  let g := algebraMap T E
  let x := Q.xCoord
  let y := Q.yCoord
  let U := W⁄T
  let u := U.a₁*x + U.a₃
  let t := x^3 + U.a₂*x^2 + U.a₄*x + U.a₆
  have hc (a : κ) : g (algebraMap κ T a) ∈ F := by
    rw [show g = _ from rfl,← IsScalarTower.algebraMap_apply κ T E]; exact F.algebraMap_mem _
  have hu : g u ∈ F := by
    rw [show u = _ from rfl,map_add,map_mul]
    exact F.add_mem (F.mul_mem (hc _) hx) (hc _)
  have ht : g t ∈ F := by
    simp only [t,map_add,map_mul,map_pow]
    exact F.add_mem (F.add_mem (F.add_mem (F.toSubfield.pow_mem hx 3) (F.mul_mem (hc _) (F.toSubfield.pow_mem hx 2)))
      (F.mul_mem (hc _) hx)) (hc _)
  let f : F[X] := X^2 + C ⟨_,hu⟩ * X - C ⟨_,ht⟩
  have he : y^2 + u*y - t = 0 := by
    unfold u t U x y
    rw [add_mul,← add_assoc]; exact (Affine.equation_iff' ..).mp (nonsingular_coords h).left
  have hd : 2*y + u ≠ 0 := by unfold u; rw [← add_assoc]; exact hs
  apply TauCeti.isSeparable_of_aeval_derivative_ne_zero (p:=f)
  · simp only [f,map_sub,map_add,map_mul,map_pow,aeval_C,aeval_X]
    exact (show g y ^ 2 + g u * g y - g t = 0 by rw [← map_pow,← map_mul,← map_add,← map_sub,he,map_zero])
  · simp [f]
    simpa only [ne_eq,one_add_one_eq_two,map_add,map_mul,map_ofNat] using (map_ne_zero_iff g g.injective).mpr hd

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]
    [Algebra T S] [Algebra S E] [IsScalarTower T S E]

namespace Marking
variable (H : Marking W T L Γ p n)
def labels (P : W.toAffine.Point) (S : Type) [Field S] [Algebra T S] (i : Fin n) : S :=
  algebraMap T S (H.point P i).xCoord

omit [DecidableEq L] in
theorem separable [IsAlgClosed κ] [W.IsElliptic] (P : W.toAffine.Point) (S : Type)
    [Field S] [Algebra T S] [Algebra S E] [IsScalarTower T S E] (x : E) (y : T) :
    IsSeparable (markedField κ x (H.labels P S)) (algebraMap T E y) := by
  let F := markedField κ x (H.labels P S)
  let B := (separableClosure F E).toSubfield.comap (algebraMap T E)
  have h (z : T) (hz : algebraMap T E z ∈ F) : z ∈ B :=
    isSeparable_algebraMap (F := F) (K := E) (⟨_,hz⟩ : F)
  refine H.spans.marks P B (fun c => h _ ?_) (fun i => ?_) y
  · rw [← IsScalarTower.algebraMap_apply κ T E]
    exact F.algebraMap_mem _
  · have hx : algebraMap T E (H.point P i).xCoord ∈ F := by
      rw [IsScalarTower.algebraMap_apply T S E]
      exact subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
    have hm := H.point_moving P i
    exact ⟨h _ hx,separable_y F hm.ne hm.simple hx⟩

omit [DecidableEq L] in
theorem bound [IsAlgClosed κ] [W.IsElliptic] (P : W.toAffine.Point) [FiniteDimensional T S]
    {h d : ℕ} {x : E} (hx : Transcendental S x)
    (hd : ∀ j : ℕ, p^j ∣ finrank T S * finrank S⟮x⟯ E * d → j ≤ h) :
    LabelBound κ x (H.labels P S) p h d :=
  label_bound T hx (H.separable P S x) hd

end Marking
end AWC.Ell
