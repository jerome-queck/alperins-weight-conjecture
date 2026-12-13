module

public import AWC.LocalAnalytic

/-! # Gluing a pair of analytic branches on a punctured neighbourhood -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
open scoped Classical
variable {q : Option ℂ} {U D B : Set ℂ} {f g : ℂ → ℂ}

def side (q : Option ℂ) (U : Set ℂ) := around q ⊓ 𝓟 U

theorem side_le (q : Option ℂ) (U : Set ℂ) : side q U ≤ around q := inf_le_left

theorem side_region (q : Option ℂ) (U : Set ℂ) : side q U ≤ region U :=
  inf_le_inf_right _ (around_le q)

theorem side_mem (q : Option ℂ) (U : Set ℂ) : ∀ᶠ z in side q U, z ∈ U :=
  (region_mem U).filter_mono (side_region q U)

theorem side_mono (q : Option ℂ) (h : B ⊆ U) : side q B ≤ side q U :=
  inf_le_inf_left _ (principal_mono.mpr h)

theorem side_sup (h : ∀ᶠ z in around q, z ∈ U ∪ D) : side q U ⊔ side q D = around q := by
  rw [side,side,← inf_sup_left,sup_principal,inf_eq_left]
  exact le_principal_iff.mpr h

theorem around_local {p : ℂ → Prop} (h : ∀ᶠ z in around q, p z) :
    ∀ᶠ z in around q, ∀ᶠ w in 𝓝 z, p w := by
  cases q with
  | some c => exact eventually_nhdsNE_eventually_nhds_iff.mpr h
  | none =>
    rw [around,Metric.cobounded_eq_cocompact] at h ⊢
    obtain ⟨K,hk,hs⟩ := mem_cocompact.mp h
    filter_upwards [hk.compl_mem_cocompact] with z hz
    exact mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds hz) hs

def merge (U : Set ℂ) (f g : ℂ → ℂ) (z : ℂ) := if z ∈ U then f z else g z

theorem merge_left (q : Option ℂ) (U : Set ℂ) (f g : ℂ → ℂ) :
    merge U f g =ᶠ[side q U] f :=
  (side_mem q U).mono fun _ hz => ite_eq_left hz

theorem merge_right (he : f =ᶠ[side q (U ∩ D)] g) : merge U f g =ᶠ[side q D] g := by
  rw [EventuallyEq,side,eventually_inf_principal] at he ⊢
  filter_upwards [he] with z hz hd
  exact ite_eq_right_iff.mpr fun hu => hz ⟨hu,hd⟩

theorem merge_diff (hu : IsOpen U) (hd : IsOpen D)
    (hc : ∀ᶠ z in around q, z ∈ U ∪ D) (he : f =ᶠ[side q (U ∩ D)] g)
    (hf : ∀ᶠ z in side q U, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in side q D, DifferentiableAt ℂ g z) :
    ∀ᶠ z in around q, DifferentiableAt ℂ (merge U f g) z := by
  rw [EventuallyEq,side,eventually_inf_principal] at he
  rw [side,eventually_inf_principal] at hf hg
  filter_upwards [around_local he,hf,hg,hc] with z hz ha hb h
  rcases h with h|h
  · exact (ha h).congr_of_eventuallyEq ((hu.eventually_mem h).mono fun w hw => ite_eq_left hw)
  apply (hb h).congr_of_eventuallyEq
  filter_upwards [hz,hd.mem_nhds h] with w hw hwd
  exact ite_eq_right_iff.mpr fun hwu => hw ⟨hwu,hwd⟩

theorem merge_tends {L : Filter ℂ} (hc : ∀ᶠ z in around q, z ∈ U ∪ D)
    (he : f =ᶠ[side q (U ∩ D)] g) (hf : Tendsto f (side q U) L) (hg : Tendsto g (side q D) L) :
    Tendsto (merge U f g) (around q) L := by
  rw [← side_sup hc,tendsto_sup]
  exact ⟨hf.congr' (merge_left _ _ _ _).symm,hg.congr' (merge_right he).symm⟩

end AWC.Sphere
