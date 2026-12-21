-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.Trace

/-!
# Trace of an idempotent over a local ring

The image of an idempotent matrix over a commutative local ring is finite
free. Factoring through a basis of the image identifies the trace with
the rank after any reduction to a field.
-/

@[expose] public section
noncomputable section
namespace AWC
open Matrix
variable {R k I : Type*} [CommRing R] [IsLocalRing R] [Field k]
    [Fintype I] [DecidableEq I]

theorem split_matrix {A : Matrix I I R} (h : IsIdempotentElem A) :
    ∃ (r : ℕ) (B : Matrix I (Fin r) R) (C : Matrix (Fin r) I R), B * C = A ∧ C * B = 1 := by
  let f := A.mulVecLin
  let V := LinearMap.range f
  let i := V.subtype
  let t := f.rangeRestrict
  have hi : t.comp i = LinearMap.id := by
    have hff : f.comp f = f := by unfold f; rw [← Matrix.mulVecLin_mul, h.eq]
    apply LinearMap.ext
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hff y)
  have : Module.Projective R V := Module.Projective.of_split i t hi
  have : Module.Free R V := Module.free_of_flat_of_isLocalRing
  let e := (Module.finBasis R V).equivFun
  let b := i.comp e.symm.toLinearMap
  let c := e.toLinearMap.comp t
  have hbc : b.comp c = f := by
    apply LinearMap.ext; intro x
    change i (e.symm (e (t x))) = _
    rw [e.symm_apply_apply]; rfl
  have hcb : c.comp b = LinearMap.id := by
    apply LinearMap.ext; intro x
    change e ((t.comp i) (e.symm x)) = _
    rw [hi, LinearMap.id_apply, e.apply_symm_apply]; rfl
  refine ⟨_, LinearMap.toMatrix' b, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hbc, Matrix.toMatrix'_mulVecLin]
  · rw [← LinearMap.toMatrix'_comp, hcb, LinearMap.toMatrix'_id]

omit [DecidableEq I] in
theorem rank_factor {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix I J k) (C : Matrix J I k) (h : C * B = 1) :
    (B * C).rank = Fintype.card J := by
  apply le_antisymm ((rank_mul_le_left B C).trans (rank_le_card_width B))
  calc
    _ = (1 : Matrix J J k).rank := rank_one.symm
    _ = (C * (B*C) * B).rank := by rw [← Matrix.mul_assoc, h, Matrix.one_mul, h]
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem local_trace {A : Matrix I I R} (h : IsIdempotentElem A) (φ : R →+* k) :
    A.trace = ((A.map φ).rank : R) := by
  obtain ⟨r, B, C, rfl, hCB⟩ := split_matrix h
  rw [Matrix.trace_mul_comm, hCB, trace_one, Matrix.map_mul, rank_factor]
  rw [← Matrix.map_mul, hCB, Matrix.map_one] <;> simp

end AWC
