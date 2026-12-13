module

public import AWC.RationalLimits
public import TauCeti.Topology.Continuum
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Finitely many possible limits force a single limit on a connected side -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set OnePoint
variable {l : Filter ℂ}

def ConnectedBasis (l : Filter ℂ) : Prop :=
  ∀ U ∈ l, ∃ B ∈ l, IsPreconnected B ∧ B ⊆ U

theorem ConnectedBasis.cluster {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (h : ConnectedBasis l) {f : ℂ → X} (hf : ∀ᶠ z in l, ContinuousAt f z) :
    IsPreconnected {x | MapClusterPt x l f} := by
  let I := {S : Set ℂ // S ∈ l ∧ IsPreconnected S ∧ ContinuousOn f S}
  have refine_mem (U : Set ℂ) (hu : U ∈ l) : ∃ S : I, S.val ⊆ U := by
    obtain ⟨B,hb,hc,hs⟩ := h _ (inter_mem hu hf)
    exact ⟨⟨B,hb,hc,fun z hz => (hs hz).2.continuousWithinAt⟩,fun z hz => (hs hz).1⟩
  have hb : l.HasBasis (fun _ : I => True) Subtype.val := by
    refine hasBasis_iff.mpr fun U => ⟨fun hu => ?_,?_⟩
    · obtain ⟨S,hs⟩ := refine_mem U hu
      exact ⟨S,trivial,hs⟩
    rintro ⟨S,_,hs⟩
    exact mem_of_superset S.property.1 hs
  have he : {x | MapClusterPt x l f} = ⋂ S : I, closure (f '' S.val) := by
    ext x
    simp only [Set.mem_ofPred_eq,MapClusterPt,(hb.map f).clusterPt_iff_forall_mem_closure,
      true_implies,mem_iInter]
  rw [he]
  have : Nonempty I := (refine_mem univ univ_mem).nonempty
  refine isPreconnected_iInter_of_directed ?_ (fun _ => isClosed_closure.isCompact)
    (fun S => (S.property.2.1.image f S.property.2.2).closure)
  intro i j
  obtain ⟨k,hk⟩ := refine_mem _ (inter_mem i.property.1 j.property.1)
  exact ⟨k,closure_mono (image_mono (hk.trans inter_subset_left)),
    closure_mono (image_mono (hk.trans inter_subset_right))⟩

theorem finite_cluster [l.NeBot] {f : ℂ → ℂ} (h : ConnectedBasis l)
    (hf : ∀ᶠ z in l, ContinuousAt f z)
    (hc : {w : ℂ | MapClusterPt w l f}.Finite) : HasLimit f l := by
  let F := fun z => (f z : OnePoint ℂ)
  have ht : IsPreconnected {w | MapClusterPt w l F} :=
    h.cluster (hf.mono fun z hz => continuous_coe.continuousAt.comp hz)
  have hs : {w | MapClusterPt w l F}.Finite := by
    apply ((hc.image ((↑) : ℂ → OnePoint ℂ)).insert ∞).subset
    intro w hw
    induction w using OnePoint.rec with
    | infty => exact mem_insert _ _
    | coe w =>
      refine Or.inr ⟨w,?_,rfl⟩
      apply mapClusterPt_iff_frequently.mpr
      intro s hs
      rw [← OnePoint.comap_coe_nhds w] at hs
      obtain ⟨U,hU,hu⟩ := hs
      exact (mapClusterPt_iff_frequently.mp hw U hU).mono fun z hz => hu hz
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_mapClusterPt (u:=F) (f:=l) (by simp)
  have hm : Tendsto f l (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 w)) :=
    tendsto_comap_iff.mpr (tendsto_nhds_of_unique_mapClusterPt
      fun x hx => ht.isDiscrete_iff_subsingleton.mp hs.isDiscrete hx hw)
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.comap_coe_nhds_infty,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact] at hm
    exact Or.inr hm
  | coe w =>
    rw [OnePoint.comap_coe_nhds] at hm
    exact Or.inl ⟨w,hm⟩

end AWC.Sphere
