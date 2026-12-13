module

public import AWC.GlueBundle

/-! # Constancy of clopen membership on sheets and transport across strips -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

theorem patch_connected (a : Bool) : IsPreconnected (patch s a) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  cases a
  · rw [patch,image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact subset_union_left)]
    let _ := s.scU
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rw [patch,image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact subset_union_right)]
    let _ := s.scD
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

def slice (a : Bool) (h : H) (x : Ω₀) : Y :=
  (bundle s k).localTriv a |>.toOpenPartialHomeomorph.symm (x,h)

theorem slice_cont (a : Bool) (h : H) :
    ContinuousOn (slice s k a h) (patch s a) :=
  ((bundle s k).localTriv a).toOpenPartialHomeomorph.symm.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ((bundle s k).mem_localTriv_target _ _).mpr hx)

theorem strip_point (j : Fin (n+1)) : ∃ x : Ω₀, x.val ∈ s.strip j := by
  have := s.left j
  obtain ⟨z,hz⟩ := (side_mem (s.q j) (s.strip j)).exists
  exact ⟨⟨z,Or.inl (s.strip_le j hz).1⟩,hz⟩

theorem match_slice (h : H) {j : Fin (n+1)} {x : Ω₀} (hx : x.val ∈ s.strip j) :
    slice s k false (k j * h) x = slice s k true h x := by
  change (⟨x,change (H:=H) s k false (idx s x) x (k j * h)⟩ : Y) =
    ⟨x,change (H:=H) s k true (idx s x) x h⟩
  simp only [change,label,level_eq s hx]
  simp

def contains (V : Set Y) (a : Bool) (h : H) : Prop :=
  slice s k a h '' patch s a ⊆ V


theorem contains_iff {V : Set Y} (hV : IsClopen V) (a : Bool) (h : H) {x : Ω₀}
    (hx : x ∈ patch s a) : contains s k V a h ↔ slice s k a h x ∈ V :=
  ⟨fun w => w (mem_image_of_mem _ hx),fun w =>
    ((patch_connected s a).image _ (slice_cont s k a h)).subset_isClopen hV
      ⟨_,mem_image_of_mem _ hx,w⟩⟩

theorem transport {V : Set Y} (hV : IsClopen V) (j : Fin (n+1)) (h : H) :
    contains s k V false (k j * h) ↔ contains s k V true h := by
  obtain ⟨x,hx⟩ := strip_point s j
  have hh := s.strip_le j hx
  rw [contains_iff s k hV false _ (x:=x) hh.1,contains_iff s k hV true _ (x:=x) hh.2,
    match_slice s k h hx]

end Gluing
end AWC.Surface
