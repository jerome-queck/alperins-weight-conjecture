module

public import AWC.FillingSpace
public import AWC.DiscExhaustion

/-! # Compactness of the filled space -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}
namespace Family
open PunctureFilling
variable (a : Family p Ω)

def inner (r : ℝ) : Set E := ⋃ i, a.chart i '' {w | ‖w.val‖ < r}

theorem inner_open (r : ℝ) : IsOpen (a.inner r) :=
  isOpen_iUnion fun i => (a.emb i).isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)

theorem outside_image {r : ℝ} (hr : 0 < r) :
    closure (p '' (a.inner r)ᶜ) ⊆ Ω := by
  intro z hz
  by_contra h
  have ht := (a.over ⟨z,h⟩).exhaust a.proj h hr
  obtain ⟨_,⟨x,hx,rfl⟩,hy⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually ht).exists
  obtain ⟨j,u,hu,rfl⟩ := hy x rfl
  exact hx (mem_iUnion.mpr ⟨⟨⟨z,h⟩,j⟩,u,hu,rfl⟩)

theorem compact : CompactSpace (PunctureFilling a.chart) := by
  apply PunctureFilling.compactSpace (r:=1/2) (by norm_num)
  exact (a.proj.compact_preimage (isClosed_closure.isCompact)
    (a.outside_image (r:=1/2) (by norm_num))).of_isClosed_subset
      (a.inner_open _).isClosed_compl (fun x hx => subset_closure (mem_image_of_mem _ hx))

end Family
end AWC.Surface
