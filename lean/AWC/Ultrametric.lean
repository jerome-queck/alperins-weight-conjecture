module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear extension for a spherically complete valued field

All norms take values in the same ordered group with zero. A linear functional
bounded on a subspace can be extended without increasing its bound. We only
need finite-dimensional spaces.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ V : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [AddCommGroup V] [Module K V] {v : Valuation K Γ}

def Spherical (v : Valuation K Γ) : Prop :=
  ∀ s : Set (K × Γ), (∀ a ∈ s, ∀ b ∈ s, v (a.1 - b.1) ≤ max a.2 b.2) →
    ∃ t : K, ∀ a ∈ s, v (t - a.1) ≤ a.2

structure Gauge (v : Valuation K Γ) (V : Type*) [AddCommGroup V] [Module K V] where
  val : V → Γ
  zero : ∀ x, val x = 0 ↔ x = 0
  smul : ∀ c : K, ∀ x, val (c • x) = v c * val x
  add : ∀ x y, val (x + y) ≤ max (val x) (val y)

namespace Gauge
variable (N : Gauge v V)

theorem neg (x : V) : N.val (-x) = N.val x := by
  simpa using N.smul (-1) x

theorem sub (x y : V) : N.val (x-y) ≤ max (N.val x) (N.val y) := by
  simpa only [sub_eq_add_neg, N.neg] using N.add x (-y)

theorem step (hv : Spherical v) (S : Submodule K V) (f : V →ₗ[K] K)
    (hf : ∀ x ∈ S, v (f x) ≤ N.val x) (b : V) (hb : b ∉ S) :
    ∃ g : V →ₗ[K] K, (∀ x ∈ S, g x = f x) ∧ ∀ x ∈ S ⊔ K ∙ b, v (g x) ≤ N.val x := by
  let D := Set.range fun x : S => (f x, N.val (b - x.val))
  obtain ⟨c,hc⟩ := hv D (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    change v (f x - f y) ≤ max (N.val (b - x.val)) (N.val (b - y.val))
    rw [← map_sub]
    apply (hf _ (S.sub_mem x.property y.property)).trans
    simpa only [sub_sub_sub_cancel_left, max_comm] using N.sub (b-y.val) (b-x.val))
  obtain ⟨l,hl,hlS⟩ := S.exists_dual_map_eq_bot_of_notMem hb inferInstance
  let g := f + ((c - f b) / l b) • l
  have hgb : g b = c := by
    simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hl]
    exact add_sub_cancel _ _
  have hg (x : V) (hx : x ∈ S) : g x = f x := by
    have h : l x ∈ S.map l := ⟨x,hx,rfl⟩
    rw [hlS, mem_bot] at h
    simp [g,h]
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨a,ha,z,hz,rfl⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
  by_cases hr : r = 0
  · rw [hr, zero_smul, add_zero, hg a ha]
    exact hf a ha
  let d : S := ⟨- r⁻¹ • a, S.smul_mem _ ha⟩
  have hd : a + r • b = r • (b - d.val) := by
    rw [smul_sub]
    simp [d,neg_smul,hr, add_comm]
  have H : v (c - f d) ≤ N.val (b - d.val) := hc _ ⟨d,rfl⟩
  rw [hd, map_smul, smul_eq_mul, map_mul, N.smul, map_sub, hgb, hg d d.property]
  exact mul_le_mul_of_nonneg_left H zero_le

variable [FiniteDimensional K V]

set_option linter.unusedSectionVars false in
theorem extend (hv : Spherical v) (S : Submodule K V) (f : V →ₗ[K] K)
    (hf : ∀ x ∈ S, v (f x) ≤ N.val x) :
    ∃ g : V →ₗ[K] K, (∀ x ∈ S, g x = f x) ∧ ∀ x, v (g x) ≤ N.val x := by
  by_cases hS : S = ⊤
  · exact ⟨f,fun _ _ => rfl,fun x => hf x (hS.symm ▸ mem_top)⟩
  obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
    by_contra! h
    exact hS (top_le_iff.mp fun x _ => h x)
  obtain ⟨g,hg,hd⟩ := N.step hv S f hf b hb
  have hlt : S < S ⊔ K ∙ b := lt_of_le_not_ge le_sup_left
    (fun h => hb (h (mem_sup_right (mem_span_singleton_self b))))
  obtain ⟨l,hl,hd'⟩ := extend hv _ g hd
  exact ⟨l,fun x hx => (hl x (hlt.le hx)).trans (hg x hx),hd'⟩
termination_by finrank K V - finrank K S
decreasing_by
  have := Submodule.finrank_lt_finrank_of_lt hlt
  have := Submodule.finrank_le (S ⊔ K ∙ b)
  omega

end Gauge
end AWC.Valued
