/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file licenses/TauCeti-LICENSE.
Authors: The Tau Ceti contributors

Backported excerpts for AWC on Lean 4.36.0 with local module names and compatibility edits.
Source at 162adb1dfdebaed6337a61c45134f1dd1ea2e0c2
https://github.com/TauCetiProject/TauCeti/blob/162adb1dfdebaed6337a61c45134f1dd1ea2e0c2/TauCeti/Analysis/Complex/RiemannSurface/Cohomology/Bergman/Lifting.lean
-/
module

public import AWC.TauBergman
public import Mathlib.Topology.Sets.OpenCover
import AWC.TauDolbeault
import Mathlib.Tactic.LinearCombination

public noncomputable section

open TauCeti
open Metric Set TopologicalSpace MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

universe u
namespace AWC.ChartBergman

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] {ι : Type*} [Finite ι]
  {e : ι → OpenPartialHomeomorph X ℂ} {W W' W'' : ι → Opens X}
  {U : ι → Set X} {c : ι → ℂ} {R : ι → ℝ≥0∞}

/-- A native middle cocycle extends to larger coordinate discs, modulo a holomorphic
zero-cochain on the middle cover. -/
theorem exists_extended_cocycle_of_middle
    (g : ι → ι → X → ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hW : ∀ i, (W i : Set X) ⊆ (e i).source) (h' : ∀ i, W' i ≤ W i)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ U i) (hcov : IsOpenCover W')
    (hg : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i j) (U i ∩ U j))
    (hg_one : ∀ i, ∀ x ∈ W' i, g i i x = 1)
    (hg_mul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x)
    (ξ : cocycles₁ g (subset_source_of_le hW h')) :
    ∃ (ζ : ι → ι → X → ℂ) (η : ι → X → ℂ),
      (∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (U i ∩ U j)) ∧
      (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, ζ i j x + g i j x • ζ j k x = ζ i k x) ∧
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (η i) (W' i)) ∧
      (∀ i j, ∀ x ∈ W' i ⊓ W' j, ζ i j x =
        BergmanSpace.representative (ξ.val i j) (e i x) + g i j x • η j x - η i x) := by
  have : CompactSpace X := by
    have hsub : (univ : Set X) ⊆ ⋃ i, closure (W i : Set X) := by
      intro x _
      obtain ⟨i, hi⟩ := hcov.exists_mem x
      exact mem_iUnion.mpr ⟨i, subset_closure (h' i hi)⟩
    exact ⟨(isCompact_iUnion hKW).of_isClosed_subset isClosed_univ hsub⟩
  have hVU (i : ι) : (W' i : Set X) ⊆ U i :=
    fun x hx ↦ hWU i (subset_closure (h' i hx))
  let f : ι → ι → X → ℂ := fun i j x ↦ BergmanSpace.representative (ξ.val i j) (e i x)
  have hf (i j : ι) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i j) (W' i ⊓ W' j) :=
    mdifferentiableOn_representative_comp_chart (he i)
      (inf_subset_source (subset_source_of_le hW h') i j) (ξ.val i j)
  have hc (i j k : ι) (x : X) (hx : x ∈ W' i ⊓ W' j ⊓ W' k) :
      f i j x + g i j x • f j k x = f i k x := by
    have hh := (mem_cocycles₁_iff g _).mp ξ.property i j k x hx
    simp only [smul_eq_mul]
    linear_combination hh
  obtain ⟨ζ, η, hζ, hζc, hη, hζη, -⟩ :=
    exists_mdifferentiableOn_cocycle_eq_add_smul_sub_of_chart_eball
      he hR hU (fun i ↦ (W' i).isOpen) hVU hcov.iSup_set_eq_univ
        hg hg_one hg_mul hf hc
  exact ⟨ζ, η, hζ, hζc, hη, hζη⟩

/-- The native middle projection is onto when the inner closure lies in the middle cover and
outer closures lie in larger coordinate discs. -/
theorem middleProjection_surjective
    (g : ι → ι → X → ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hW : ∀ i, (W i : Set X) ⊆ (e i).source) (h' : ∀ i, W' i ≤ W i)
    (hR : ∀ i, eball (c i) (R i) ⊆ (e i).target)
    (hU : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (R i))
    (hKW : ∀ i, IsCompact (closure (W i : Set X)))
    (hWU : ∀ i, closure (W i : Set X) ⊆ U i) (hcov : IsOpenCover W')
    (hIW : ∀ i, closure (W'' i : Set X) ⊆ W' i)
    (hg : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i j) (U i ∩ U j))
    (hg_one : ∀ i, ∀ x ∈ W' i, g i i x = 1)
    (hg_mul : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, g i j x * g j k x = g i k x) :
    Function.Surjective (middleProjection (W'' := W'') g hW h'
      (fun i ↦ subset_closure.trans (hIW i))) := by
  let h'' : ∀ i, W'' i ≤ W' i := fun i ↦ subset_closure.trans (hIW i)
  intro ξ
  obtain ⟨ζ, η, hζ, hζc, hη, hζη⟩ :=
    exists_extended_cocycle_of_middle g he hW h' hR hU hKW hWU hcov hg hg_one hg_mul ξ
  have hKeW (i : ι) : closure (W i : Set X) ⊆ (e i).source := by
    intro x hx
    have hxU := hWU i hx
    rw [hU i] at hxU
    exact hxU.1
  have houter := exists_cocycle_representative_eq (e := e) (W := W) (U := U)
    g he hKW hWU hKeW ζ hζ hζc
  obtain ⟨Z, hZc, hZ⟩ := houter
  have hKI (i : ι) : IsCompact (closure (W'' i : Set X)) :=
    (hKW i).of_isClosed_subset isClosed_closure
      (fun x hx ↦ subset_closure (h' i (hIW i hx)))
  choose H hH using fun i ↦ exists_representative_eq (e := e i) (V := W'' i)
    (S := W' i) (f := η i) (he i) (hKI i) (hIW i)
    (fun x hx ↦ hW i (h' i (hIW i hx))) (hη i)
  have hneg (i : ι) (x : X) (hx : x ∈ W'' i) :
      BergmanSpace.representative ((-H) i) (e i x) = -η i x := by
    rw [Pi.neg_apply, BergmanSpace.representative_neg _
      ((e i).map_mem_imageOpens (hW i (h' i (h'' i hx))) hx), hH i x hx]
  have ht : (Z, ξ.val, -H) ∈ compatibleTriples g hW h' h'' := by
    rw [mem_compatibleTriples_iff]
    refine ⟨hZc, ξ.property, fun i j x hx ↦ ?_⟩
    rw [hZ i j x ⟨h' i (h'' i hx.1), h' j (h'' j hx.2)⟩,
      hneg j x hx.2, hneg i x hx.1]
    have hh := hζη i j x ⟨h'' i hx.1, h'' j hx.2⟩
    simp only [smul_eq_mul] at hh
    linear_combination -hh
  exact ⟨⟨(Z, ξ.val, -H), ht⟩, Subtype.ext (coe_middleProjection g hW h' h'' _)⟩

end AWC.ChartBergman
