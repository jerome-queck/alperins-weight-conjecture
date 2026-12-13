module

public import AWC.LocalDiscs

/-! # The portions near the added points exhaust the ends -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

theorem Projection.compact_preimage (hp : Projection p Ω)
    {K : Set B} (hk : IsCompact K) (hl : K ⊆ Ω) : IsCompact (p ⁻¹' K) := by
  have h := (hp.covering.mono hl).isCoveringMap_restrictPreimage
  have hfin (y : K) : Finite (K.restrictPreimage p ⁻¹' {y}) := by
    apply finite_coe_iff.mp
    exact ((hp.finite y.val).preimage Subtype.val_injective.injOn).subset fun x hx =>
      congrArg Subtype.val (show K.restrictPreimage p x = y from hx)
  let _ := isCompact_iff_compactSpace.mp hk
  apply isCompact_iff_compactSpace.mpr
  rw [← isCompact_univ_iff]
  simpa using (h.isProperMap hfin).isCompact_preimage isCompact_univ

theorem Ends.exhaust (d : Ends p Ω z) (hp : Projection p Ω) (hz : z ∉ Ω)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ y in 𝓝 z,
      ∀ x, p x = y → ∃ (j : d.J) (u : 𝔻*), ‖u.val‖ < r ∧ d.φ j u = x := by
  have hn : ∀ᶠ w : ℂ in 𝓝 0, ∀ j : d.J, ‖w‖ < r ^ d.e j := by
    apply eventually_all.mpr
    intro j
    simpa only [mem_ball_zero_iff] using
      (eventually_mem_set.mpr (ball_mem_nhds (0 : ℂ) (pow_pos hr (d.e j))))
  have hzero : 𝓝 z = map d.f (𝓝 0) := by rw [d.emb.map_nhds_eq,d.zero]
  rw [hzero]
  apply eventually_map.mpr
  filter_upwards [hn,ball_mem_nhds (0 : ℂ) one_pos] with w hw hw' x he
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz ((he.trans d.zero) ▸ hp.land x)
  obtain ⟨j,u,rfl⟩ := d.cover x ⟨⟨w,hw',hw0⟩,he.symm⟩
  have hue := d.emb.injective ((d.power j u).symm.trans he)
  refine ⟨j,u,?_,rfl⟩
  have hnorm := hw j
  rw [← hue,norm_pow] at hnorm
  exact lt_of_not_ge fun h => hnorm.not_ge (pow_le_pow_left₀ hr.le h _)

end AWC.Surface
