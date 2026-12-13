module

public import AWC.Ultrametric

/-!
# Simultaneous coordinates over a valued field

When the reduced unit ball splits across the valuations, take coordinates
on the individual residual pieces. Bounded lifts, one valuation at a time,
combine to give a linear isometry onto a coordinate space.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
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
