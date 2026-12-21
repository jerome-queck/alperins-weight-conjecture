-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Ultrametric

/-! # Unit vectors supported at a single valuation -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

theorem Gauge.detect {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (N : Gauge v M) (hs : Spherical v) (x : M) (hx : N.val x = 1) :
    ∃ g : M →ₗ[K] K, g x = 1 ∧ ∀ y, v (g y) ≤ N.val y := by
  have hn : x ∉ (⊥ : Submodule K M) := by
    intro h
    exact zero_ne_one (((N.zero x).mpr h).symm.trans hx)
  obtain ⟨l,hl,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let f := (l x)⁻¹ • l
  have he : f x = 1 := inv_mul_cancel₀ hl
  obtain ⟨g,hg,hb⟩ := N.extend hs (K ∙ x) f (by
    intro z hz
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    rw [N.smul,hx,map_smul,he,smul_eq_mul,mul_one,mul_one])
  exact ⟨g, (hg _ (mem_span_singleton_self x)).trans he, hb⟩

def Splits (w : I → Valuation E Γ) (V : Submodule K E) : Prop :=
  ∀ (i : I) (x : V), Bounded w x.val → ∃ y : V, w i (x.val - y.val) < 1 ∧
    ∀ j, j ≠ i → w j y.val < 1

def Isolated (w : I → Valuation E Γ) (i : I) (x : E) : Prop :=
  w i x = 1 ∧ ∀ j, j ≠ i → w j x < 1

theorem Isolated.bounded {i : I} {x : E} (h : Isolated w i x) : Bounded w x := by
  intro j
  by_cases he : j = i
  · rw [he,h.1]
  exact (h.2 _ he).le

theorem equal_of_close {w : Valuation E Γ} {x y : E} (h : w x = 1)
    (hc : w (x-y) < 1) : w y = 1 := by
  rw [← h] at hc
  simpa [h] using w.map_sub_eq_of_lt_left hc

theorem unit_of_ne_zero [Fintype I] [Nonempty I] (hw : Over v w) (ho : Surjective v)
    (W : Submodule K V) (x : V) (hx : x ∈ W) (hne : x ≠ 0) :
    ∃ (i : I) (y : V), y ∈ W ∧ Bounded w y.val ∧ w i y.val = 1 := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => w j x.val) Finset.univ_nonempty
  obtain ⟨r,hr⟩ := ho (w i x.val)
  have hr0 : v r ≠ 0 := hr.trans_ne ((w i).ne_zero_iff.mpr fun h => hne (Subtype.ext h))
  refine ⟨i,r⁻¹ • x,W.smul_mem _ hx,fun j => ?_,?_⟩
  · rw [coe_smul,hw.smul,map_inv₀,inv_mul_le_iff₀ (pos_of_ne_zero hr0),mul_one,hr]
    exact hi j (Finset.mem_univ _)
  · rw [coe_smul,hw.smul,map_inv₀,← hr,inv_mul_cancel₀ hr0]

def RestrictedSplit (w : I → Valuation E Γ) (W : Submodule K V) : Prop :=
  ∀ (i : I) (x : V), x ∈ W → Bounded w x.val → ∃ y ∈ W,
    w i (x.val - y.val) < 1 ∧ ∀ j, j ≠ i → w j y.val < 1

theorem RestrictedSplit.pivot [Fintype I] [Nonempty I] (hw : Over v w)
    (ho : Surjective v) {W : Submodule K V} (h : RestrictedSplit w W) (hn : W ≠ ⊥) :
    ∃ (i : I) (x : V), x ∈ W ∧ Isolated w i x.val := by
  obtain ⟨x,hx,hnx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,y,hy,hb,he⟩ := unit_of_ne_zero hw ho W x hx hnx
  obtain ⟨z,hz,hc,hs⟩ := h i y hy hb
  exact ⟨i,z,hz,equal_of_close he hc,hs⟩

end AWC.Valued
