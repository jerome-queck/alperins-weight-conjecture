-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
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

section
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

end

/-!
## Simultaneous coordinates over a valued field

When the reduced unit ball splits across the valuations, take coordinates
on the individual residual pieces. Bounded lifts, one valuation at a time,
combine to give a linear isometry onto a coordinate space.
-/

variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

def Bounded (w : I → Valuation E Γ) (x : E) : Prop := ∀ i, w i x ≤ 1

def Over (v : Valuation K Γ) (w : I → Valuation E Γ) : Prop :=
  ∀ i c, w i (algebraMap K E c) = v c

theorem Over.smul (h : Over v w) (i : I) (c : K) (x : E) :
    w i (c • x) = v c * w i x := by
  rw [Algebra.smul_def, map_mul, h i]

def Over.gauge (h : Over v w) (i : I) (V : Submodule K E) : Gauge v V where
  val x := w i x
  zero _ := (w i).zero_iff.trans Submodule.coe_eq_zero
  add _ _ := map_add_le_max _ _ _
  smul c x := h.smul _ c x

structure Coordinates (v : Valuation K Γ) (w : I → Valuation E Γ)
    (V : Submodule K E) (label : A → I) where
  over : Over v w
  onto : Surjective v
  f : V →ₗ[K] A → K
  small : ∀ a x, v (f x a) ≤ w (label a) x
  sees : ∀ i (x : V), Bounded w x.val → w i x.val = 1 →
    ∃ a, label a = i ∧ v (f x a) = 1

namespace Coordinates
variable {label : A → I} (C : Coordinates v w V label)

theorem low (i : I) (x : V) (hx : Bounded w x.val) (h : ∀ a, label a = i → C.f x a = 0) :
    w i x.val < 1 := by
  refine lt_of_le_of_ne (hx i) fun he => ?_
  obtain ⟨a,ha,hu⟩ := C.sees i x hx he
  rw [h a ha, map_zero] at hu
  exact zero_ne_one hu

variable [Fintype I] [Nonempty I]

theorem of_low (x : V) (h : ∀ a, v (C.f x a) ≤ 1) : Bounded w x.val := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => w j x.val) Finset.univ_nonempty
  suffices w i x.val ≤ 1 from fun j => (hi j (Finset.mem_univ _)).trans this
  by_contra! hn
  obtain ⟨r,hr⟩ := C.onto (w i x.val)
  have hr0 : v r ≠ 0 := hr ▸ ne_of_gt (zero_lt_one.trans hn)
  have hm (j : I) : w j (r⁻¹ • x).val = w j x / v r := by
    rw [coe_smul, C.over.smul, map_inv₀, div_eq_inv_mul]
  have hb : Bounded w (r⁻¹ • x).val := fun j => by
    rw [hm, div_le_iff₀ (pos_of_ne_zero hr0), one_mul, hr]
    exact hi _ (Finset.mem_univ _)
  obtain ⟨a,_,ha⟩ := C.sees i _ hb (by rw [hm, ← hr, div_self hr0])
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    ← div_eq_inv_mul, div_eq_one_iff_eq (pos_of_ne_zero hr0).ne'] at ha
  exact hn.not_ge (by rw [← hr, ← ha]; exact h a)

theorem injective : Injective C.f := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr fun x hx => ?_
  have h : ∀ a, C.f x a = 0 := fun a => congrFun (LinearMap.mem_ker.mp hx) a
  by_contra hne
  have hx0 : x.val ≠ 0 := fun he => hne (show x = 0 from Subtype.ext he)
  let i : I := Classical.arbitrary _
  obtain ⟨r,hr⟩ := C.onto (w i x.val)
  have hr0 : v r ≠ 0 := hr.trans_ne ((w i).ne_zero_iff.mpr hx0)
  have hz (a : A) : C.f (r⁻¹ • x) a = 0 := by simp [h]
  have hl := C.low i (r⁻¹ • x) (C.of_low _ fun a => by rw [hz,map_zero]; exact zero_le)
    (fun a _ => hz a)
  rw [coe_smul, C.over.smul, map_inv₀, ← hr, inv_mul_cancel₀ hr0] at hl
  exact lt_irrefl _ hl

variable [Fintype A] [FiniteDimensional K V]

theorem bijective (hd : finrank K V = Fintype.card A) : Bijective C.f :=
  ⟨C.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hd.trans (finrank_pi K).symm)).mp C.injective⟩

end Coordinates

end AWC.Valued
