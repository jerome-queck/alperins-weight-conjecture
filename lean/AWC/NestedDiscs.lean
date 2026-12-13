module

public import AWC.TauBergmanLift
public import TauCeti.Geometry.Manifold.CoordinateBall

/-! # Four nested families of discs refining an open cover -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TopologicalSpace Metric TauCeti RiemannSurface ChartBergman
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
end AWC.Surface
