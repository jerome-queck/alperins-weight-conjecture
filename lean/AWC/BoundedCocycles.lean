/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 AWC contributors.
Released under Apache 2.0 license as described in licenses/TauCeti-LICENSE.

Adapted from TauCeti's chart cochains at 8da081f38942c3b2b4930ac863f772106d6ef9d8,
Analysis/Complex/RiemannSurface/Cohomology/Bergman/Cochains.lean.
We use scalar bounded holomorphic functions with the supremum norm throughout.
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Topology.OpenPartialHomeomorph.ChartOpens
public import TauCeti.Analysis.Normed.Operator.Compact.Pi
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Sets.OpenCover
public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.DolbeaultGluing
public import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# Bounded holomorphic cocycles

Each overlap is read in its first chart. Point evaluations give a closed
space of cocycles. Shrinking the charts gives a compact map by Montel.
-/

@[expose] public section
noncomputable section
namespace AWC.Surface

section
open Set TopologicalSpace TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped Manifold
open OpenPartialHomeomorph (imageOpens_mono)

abbrev Bounded (U : Opens ℂ) := boundedHolomorphicFunctions ℂ U

def evaluate {U : Opens ℂ} (z : ℂ) : Bounded U →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => extend f z
      map_add' := fun f g => by rw [extend_add]; rfl
      map_smul' := fun c f => by rw [extend_smul]; rfl } 1
    fun f => (norm_extend_apply_le f z).trans (one_mul _).symm.le

theorem restrict_value {U V : Opens ℂ} (h : V ≤ U) (f : Bounded U) {z : ℂ} (hz : z ∈ V) :
    extend (restrict h f) z = extend f z := by
  rw [extend_apply _ ⟨z, hz⟩, BoundedHolomorphicFunctions.restrict_apply, extend_apply _ ⟨z, h hz⟩]

variable {X ι : Type*} [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X ℂ}
    {W V : ι → Opens X}

abbrev Cochains (e : ι → OpenPartialHomeomorph X ℂ) (W : ι → Opens X) :=
  (i j : ι) → Bounded ((e i).imageOpens (W i ⊓ W j))

def project (e : ι → OpenPartialHomeomorph X ℂ) (W : ι → Opens X) (i j : ι) :
    Cochains e W →L[ℂ] Bounded ((e i).imageOpens (W i ⊓ W j)) :=
  (ContinuousLinearMap.proj (φ := fun j => Bounded ((e i).imageOpens (W i ⊓ W j))) j).comp
    (ContinuousLinearMap.proj
      (φ := fun i => (j : ι) → Bounded ((e i).imageOpens (W i ⊓ W j))) i)

def readAt (e : ι → OpenPartialHomeomorph X ℂ) (W : ι → Opens X) (i j : ι) (x : X) :
    Cochains e W →L[ℂ] ℂ :=
  (evaluate (e i x)).comp (project e W i j)

def cocycles (e : ι → OpenPartialHomeomorph X ℂ) (W : ι → Opens X) :
    Submodule ℂ (Cochains e W) :=
  ⨅ (i) (j) (k) (x) (_ : x ∈ W i ⊓ W j ⊓ W k),
    LinearMap.ker ((readAt e W i j x + readAt e W j k x - readAt e W i k x).toLinearMap)

theorem mem_cocycles {ξ : Cochains e W} :
    ξ ∈ cocycles e W ↔ ∀ i j k, ∀ x ∈ W i ⊓ W j ⊓ W k,
      extend (ξ i j) (e i x) + extend (ξ j k) (e j x) = extend (ξ i k) (e i x) := by
  simp [cocycles, sub_eq_zero]
  rfl

theorem closed_cocycles : IsClosed (cocycles e W : Set (Cochains e W)) := by
  simp only [cocycles, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun x => isClosed_iInter fun _ =>
      (readAt e W i j x + readAt e W j k x - readAt e W i k x).isClosed_ker

instance : CompleteSpace (cocycles e W) := closed_cocycles.completeSpace_coe

def shrink (e : ι → OpenPartialHomeomorph X ℂ) (h : ∀ i, V i ≤ W i) :
    Cochains e W →L[ℂ] Cochains e V :=
  ContinuousLinearMap.piMap fun i => ContinuousLinearMap.piMap fun j =>
    restrict (imageOpens_mono (inf_le_inf (h i) (h j)))

variable (hs : ∀ i, (W i : Set X) ⊆ (e i).source)

include hs in
theorem shrink_value (h : ∀ i, V i ≤ W i) (ξ : Cochains e W) (i j : ι) {x : X}
    (hx : x ∈ V i ⊓ V j) : extend (shrink e h ξ i j) (e i x) = extend (ξ i j) (e i x) :=
  restrict_value _ _ ((e i).map_mem_imageOpens (hs i (h i hx.1)) hx)

include hs in
theorem shrink_mem (h : ∀ i, V i ≤ W i) (ξ : cocycles e W) :
    shrink e h ξ.val ∈ cocycles e V := by
  rw [mem_cocycles]
  intro i j k x hx
  rw [shrink_value hs _ _ _ _ hx.1, shrink_value hs _ _ _ _ ⟨hx.1.2, hx.2⟩,
    shrink_value hs _ _ _ _ ⟨hx.1.1, hx.2⟩]
  exact mem_cocycles.mp ξ.property i j k x ⟨⟨h i hx.1.1, h j hx.1.2⟩, h k hx.2⟩

def res (hs : ∀ i, (W i : Set X) ⊆ (e i).source) (h : ∀ i, V i ≤ W i) :
    cocycles e W →L[ℂ] cocycles e V :=
  ((shrink e h).comp (cocycles e W).subtypeL).codRestrict _ (shrink_mem hs h)

theorem compact_res [CompactSpace X] [Finite ι] (hc : ∀ i, closure (V i : Set X) ⊆ W i) :
    IsCompactOperator (res hs (fun i => subset_closure.trans (hc i))) := by
  let h : ∀ i, V i ≤ W i := fun i => subset_closure.trans (hc i)
  have hk : IsCompactOperator (shrink e h) := by
    apply IsCompactOperator.pi
    intro i
    apply IsCompactOperator.pi
    intro j
    have hsub : closure ((V i ⊓ V j : Opens X) : Set X) ⊆ (W i ⊓ W j : Opens X) :=
      fun x hx => ⟨hc i (closure_mono inter_subset_left hx), hc j (closure_mono inter_subset_right hx)⟩
    have he := hsub.trans (show ((W i ⊓ W j : Opens X) : Set X) ⊆ (e i).source from
      fun _ hx => hs i hx.1)
    have hp : IsCompact (closure ((V i ⊓ V j : Opens X) : Set X)) := isClosed_closure.isCompact
    have ha := isCompactOperator_restrict_of_isCompact_closure (E := ℂ)
      ((e i).isCompact_closure_imageOpens hp he) ((e i).closure_imageOpens_subset hp he hsub)
    exact ha.comp_clm (project e W i j)
  exact (hk.comp_clm (cocycles e W).subtypeL).codRestrict (shrink_mem hs h) closed_cocycles

end

/-! ## Four nested families of discs refining an open cover -/

section
open Function Set TopologicalSpace Metric TauCeti
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]

structure Discs (X ι : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  e : ι → OpenPartialHomeomorph X ℂ
  c : ι → ℂ
  r : ι → ℝ≥0∞
  U : ι → Set X
  W : ι → Opens X
  V : ι → Opens X
  B : ι → Opens X
  he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X
  hr : ∀ i, eball (c i) (r i) ⊆ (e i).target
  hu : ∀ i, U i = (e i).source ∩ e i ⁻¹' eball (c i) (r i)
  wu : ∀ i, closure (W i : Set X) ⊆ U i
  vw : ∀ i, closure (V i : Set X) ⊆ W i
  bv : ∀ i, closure (B i : Set X) ⊆ V i
  cov : IsOpenCover B

theorem nested_discs {κ : Type*} (O : κ → Opens X) (h : IsOpenCover O) :
    ∃ (ι : Type) (_ : Finite ι) (s : Discs X ι), ∀ i, ∃ k, s.U i ⊆ O k := by
  obtain ⟨ι,hι,e,c,r,he,hp,ht,ho,hc⟩ := exists_finite_preimageBall_cover (H:=ℂ) 4 h
  have hle (i : ι) {a : ℝ} (ha : a ≤ 4*r i) :
      closedBall (c i) a ⊆ (e i).target := (closedBall_subset_closedBall ha).trans (ht i)
  refine ⟨ι,hι,{
    e := e
    c := c
    r := fun i => ENNReal.ofReal (4*r i)
    U := fun i => (e i).preimageBall (c i) (4*r i)
    W := fun i => (e i).preimageBall (c i) (3*r i)
    V := fun i => (e i).preimageBall (c i) (2*r i)
    B := fun i => (e i).preimageBall (c i) (r i)
    he := fun i => IsManifold.subset_maximalAtlas (he i)
    hr := fun i => by rw [eball_ofReal]; exact ball_subset_closedBall.trans (ht i)
    hu := fun i => by rw [eball_ofReal,OpenPartialHomeomorph.coe_preimageBall]
    wu := fun i => OpenPartialHomeomorph.closure_preimageBall_subset
      (hle i (by linarith [hp i])) (by linarith [hp i])
    vw := fun i => OpenPartialHomeomorph.closure_preimageBall_subset
      (hle i (by linarith [hp i])) (by linarith [hp i])
    bv := fun i => OpenPartialHomeomorph.closure_preimageBall_subset
      (hle i (by linarith [hp i])) (by linarith [hp i])
    cov := .mk hc },?_⟩
  intro i
  obtain ⟨k,hk⟩ := ho i
  refine ⟨k,fun x hx => ?_⟩
  have hm := (OpenPartialHomeomorph.mem_preimageBall (e:=e i) (c:=c i) (r:=4*r i)).mp (show x ∈ (e i).preimageBall (c i) (4*r i) from hx)
  exact hk ⟨e i x,ball_subset_closedBall hm.2,(e i).left_inv hm.1⟩

namespace Discs
variable (s : Discs X ι)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem src (i : ι) : (s.W i : Set X) ⊆ (s.e i).source := by
  intro x hx
  have h := s.wu i (subset_closure hx)
  rw [s.hu] at h
  exact h.1

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem leW (i : ι) : s.V i ≤ s.W i := subset_closure.trans (s.vw i)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem leV (i : ι) : s.B i ≤ s.V i := subset_closure.trans (s.bv i)

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem cover : IsOpenCover s.V := by
  refine .mk (eq_top_iff.mpr fun x _ => ?_)
  obtain ⟨i,hi⟩ := s.cov.exists_mem x
  exact Opens.mem_iSup.mpr ⟨i,s.leV i hi⟩

end Discs

end

/-! ## Reading bounded functions and cocycles in surface charts -/

open Function Set TopologicalSpace TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped Manifold
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e : OpenPartialHomeomorph X ℂ} {V : Opens X}

theorem chart_read (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hv : (V : Set X) ⊆ e.source)
    (u : Bounded (e.imageOpens V)) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend u ∘ e) V :=
  (differentiableOn_extend u).mdifferentiableOn.comp
    (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono hv)
    fun _ hx => e.map_mem_imageOpens (hv hx) hx

theorem chart_write [CompactSpace X] {S : Set X} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hv : (V : Set X) ⊆ e.source) (hs : closure (V : Set X) ⊆ S) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S) :
    ∃ u : Bounded (e.imageOpens V), ∀ x ∈ V, extend u (e x) = f x := by
  have hd : DifferentiableOn ℂ (f ∘ e.symm) (e.imageOpens V) :=
    ((hf.mono (subset_closure.trans hs)).comp
      (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono
        e.imageOpens_subset_target) fun _ hz => (e.mem_imageOpens.mp hz).2).differentiableOn
  obtain ⟨C, hC⟩ := isClosed_closure.isCompact.exists_bound_of_continuousOn
    (hf.continuousOn.mono hs)
  refine ⟨BoundedHolomorphicFunctions.of _ _ hd C
    (fun _ hz => hC _ (subset_closure (e.mem_imageOpens.mp hz).2)), fun x hx => ?_⟩
  rw [extend_apply _ ⟨e x, e.map_mem_imageOpens (hv hx) hx⟩,
    of_apply, comp_apply, e.left_inv (hv hx)]

namespace Discs
variable (s : Discs X ι) {W : ι → Opens X}

/-- On a smaller cover an ordinary holomorphic cocycle becomes bounded. -/
theorem chart_cocycle [CompactSpace X]
    (hs : ∀ i, (W i : Set X) ⊆ (s.e i).source)
    (hu : ∀ i, closure (W i : Set X) ⊆ s.U i) (f : ι → ι → X → ℂ)
    (hf : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i j) (s.U i ∩ s.U j))
    (hc : ∀ i j k, ∀ x ∈ s.U i ∩ s.U j ∩ s.U k, f i j x + f j k x = f i k x) :
    ∃ ξ : cocycles s.e W, ∀ i j, ∀ x ∈ W i ⊓ W j, extend (ξ.val i j) (s.e i x) = f i j x := by
  have hu' (i j : ι) : closure ((W i ⊓ W j : Opens X) : Set X) ⊆ s.U i ∩ s.U j :=
    fun _ hx => ⟨hu i (closure_mono inter_subset_left hx), hu j (closure_mono inter_subset_right hx)⟩
  choose a ha using fun i j =>
    chart_write (V := W i ⊓ W j) (s.he i) (fun _ hx => hs i hx.1) (hu' i j) (hf i j)
  refine ⟨⟨a, mem_cocycles.mpr ?_⟩, ha⟩
  intro i j k x hx
  rw [ha i j x hx.1, ha j k x ⟨hx.1.2, hx.2⟩, ha i k x ⟨hx.1.1, hx.2⟩]
  exact hc i j k x
    ⟨⟨hu i (subset_closure hx.1.1), hu j (subset_closure hx.1.2)⟩, hu k (subset_closure hx.2)⟩

end Discs

end AWC.Surface
