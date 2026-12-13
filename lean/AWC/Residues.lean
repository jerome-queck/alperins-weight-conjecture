module

public import AWC.UnitVector
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Residue maps and reductions of spaces of sections -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

variable {k : Type*} [Field k]

structure Reduction (v : Valuation K Γ) (k : Type*) [Field k] where
  red : K → k
  add : ∀ {x y}, v x ≤ 1 → v y ≤ 1 → red (x+y) = red x + red y
  mul : ∀ {x y}, v x ≤ 1 → v y ≤ 1 → red (x*y) = red x * red y
  zero : ∀ {x}, v x ≤ 1 → (red x = 0 ↔ v x < 1)
  one : red 1 = 1
  onto : ∀ a, ∃ x, v x ≤ 1 ∧ red x = a

namespace Reduction
open IsLocalRing

abbrev Residue (v : Valuation K Γ) := ResidueField v.valuationSubring

def canonical (v : Valuation K Γ) : Reduction v (Residue v) := by
  classical
  let r := fun x : K => if h : v x ≤ 1 then residue v.valuationSubring ⟨x,h⟩ else 0
  have hr {x} (hx : v x ≤ 1) : r x = residue v.valuationSubring ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨r, fun {x y} hx hy => ?_, fun {x y} hx hy => ?_, fun {x} hx => ?_, ?_, ?_⟩
  · rw [hr hx,hr hy,← map_add,hr (v.map_add_le hx hy)]; rfl
  · have hm : v (x*y) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx zero_le).trans (by rwa [one_mul])
    rw [hr hx,hr hy,← map_mul,hr hm]; rfl
  · rw [hr hx, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  · rw [hr (map_one v).le]
    exact map_one (residue _)
  · intro a
    obtain ⟨x,hx⟩ := residue_surjective (R := v.valuationSubring) a
    exact ⟨x,x.property,(hr x.property).trans hx⟩

variable (r : Reduction v k)
@[simp] theorem at_zero : r.red 0 = 0 :=
  (r.zero (map_zero v ▸ (zero_le : (0 : Γ) ≤ 1))).mpr (by simp)

theorem sub {x y} (hx : v x ≤ 1) (hy : v y ≤ 1) : r.red (x-y) = r.red x - r.red y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← r.add (v.map_sub_le hx hy) hy, sub_add_cancel]

theorem eq {x y} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    r.red x = r.red y ↔ v (x-y) < 1 := by
  rw [← sub_eq_zero, ← r.sub hx hy, r.zero (v.map_sub_le hx hy)]

end Reduction

variable {X : Type*} [AddCommGroup X] [Module k X]

structure ResidualMap (v : Valuation K Γ) (w : I → Valuation E Γ)
    (k X : Type*) [Field k] [AddCommGroup X] [Module k X] where
  over : Over v w
  map : E → X
  add : ∀ {x y}, Bounded w x → Bounded w y → map (x+y) = map x + map y
  zero : map 0 = 0
  scale : ∀ a : k, ∃ b : K, v b ≤ 1 ∧ ∀ x, Bounded w x → map (b • x) = a • map x
  close : ∀ {x y}, Bounded w x → Bounded w y → map x = map y → ∀ i, w i (x-y) < 1

namespace ResidualMap
variable (R : ResidualMap v w k X)

def space (W : Submodule K V) : Submodule k X where
  carrier := {z | ∃ x ∈ W, Bounded w x.val ∧ R.map x.val = z}
  zero_mem' := ⟨0,W.zero_mem,fun i => by simp,R.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,hb,rfl⟩ ⟨y,hy,hc,rfl⟩
    exact ⟨x+y,W.add_mem hx hy,fun i => (w i).map_add_le (hb i) (hc i),R.add hb hc⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,hb,rfl⟩
    obtain ⟨b,hv,h⟩ := R.scale a
    exact ⟨b • x,W.smul_mem b hx,fun i => by
      rw [coe_smul,R.over.smul]; exact (mul_le_mul_of_nonneg_right hv zero_le).trans
        (by rw [one_mul]; exact hb i),h x hb⟩

theorem mono {U W : Submodule K V} (h : U ≤ W) : R.space U ≤ R.space W := by
  rintro _ ⟨x,hx,hb,rfl⟩
  exact ⟨x,h hx,hb,rfl⟩

end ResidualMap
end AWC.Valued
