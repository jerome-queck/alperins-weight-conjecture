module

public import AWC.RegularCover
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-! # A holomorphic disc around one omitted value avoiding all others -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology Metric TauCeti
open scoped Manifold ContDiff
local notation "B" => OnePoint ℂ
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})
variable {E : Type} [TopologicalSpace E] {p : E → B} {Ω : Set B} {z : B}

structure Window (Ω : Set B) (z : B) where
  f : ℂ → B
  zero : f 0 = z
  emb : IsOpenEmbedding f
  smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f
  inside : ∀ w : 𝔻*, f w ∈ Ω

theorem sphere_param (z : B) : ∃ f : ℂ → B, f 0 = z ∧ IsOpenEmbedding f ∧
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  induction z using OnePoint.rec with
  | infty =>
    exact ⟨OnePoint.invChart.symm,OnePoint.invChart_symm_zero,
      OnePoint.invChart.symm.isOpenEmbedding (by simp),OnePoint.contMDiff_invChart_symm⟩
  | coe z =>
    exact ⟨fun w => ((z+w : ℂ) : B),by simp,
      OnePoint.isOpenEmbedding_coe.comp (Homeomorph.addLeft z).isOpenEmbedding,
      OnePoint.contMDiff_coe.comp (contDiff_const.add contDiff_id).contMDiff⟩

theorem window_exists (h : Ωᶜ.Finite) (z : B) : Nonempty (Window Ω z) := by
  obtain ⟨f,hf,he,hs⟩ := sphere_param z
  have hn : f ⁻¹' (Ωᶜ \ {z})ᶜ ∈ 𝓝 (0 : ℂ) :=
    (h.sdiff.isClosed.isOpen_compl.preimage he.continuous).mem_nhds (by simp [hf])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hn
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨⟨fun w => f (r*w),by simpa using hf,
    he.comp (Homeomorph.mulLeft₀ _ hr0).isOpenEmbedding,
    hs.comp (contDiff_const.mul contDiff_id).contMDiff,?_⟩⟩
  intro w
  have hw : ‖(w : ℂ)‖ < 1 := by simpa [mem_ball] using w.property.1
  have h' : (r : ℂ) * w.val ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left hw hr
  by_contra hout
  exact hr' h' ⟨hout,fun hz => w.property.2 (eq_zero_of_ne_zero_of_mul_left_eq_zero hr0
    (he.injective ((show f (r*w.val) = z from hz).trans hf.symm)))⟩

namespace Window
variable (d : Window Ω z)

def punctured (w : 𝔻*) := d.f w

theorem embedding : IsOpenEmbedding d.punctured :=
  d.emb.comp (isOpen_ball.sdiff isClosed_singleton).isOpenEmbedding_subtypeVal

theorem subset : range d.punctured ⊆ Ω := range_subset_iff.mpr d.inside

end Window
end AWC.Surface
