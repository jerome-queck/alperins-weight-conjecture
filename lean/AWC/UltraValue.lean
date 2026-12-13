module

public import AWC.ExtendValuation
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # An ambient valued field for finding intersections of balls -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev Hyper (α : Type*) := Germ U α

namespace Hyper

theorem repr {α : Type*} (a : Hyper α) : ∃ b : ℕ → α, (b : Hyper α) = a :=
  Germ.inductionOn a fun f => ⟨f,rfl⟩

scoped instance valueGroup : LinearOrderedCommGroupWithZero (Hyper Γ) where
  __ := Germ.instGroupWithZero
  __ := Germ.instCommMonoid
  __ := Germ.instLinearOrder
  __ := Germ.instOrderBot
  isBot_zero x := Germ.inductionOn x fun _ => Germ.coe_le.mpr (Eventually.of_forall fun _ => zero_le)
  mul_lt_mul_of_pos_left a := Germ.inductionOn a fun _f hf y z => Germ.inductionOn₂ y z
    fun _g _h hgh => Germ.coe_lt.mpr ((Germ.coe_lt.mp hf).mp
      ((Germ.coe_lt.mp hgh).mono fun _ => mul_lt_mul_of_pos_left))

def val (v : Valuation K Γ) : Valuation (Hyper K) (Hyper Γ) where
  toFun := Germ.map v
  map_zero' := congrArg (Germ.const (l := U)) (map_zero v)
  map_one' := congrArg (Germ.const (l := U)) (map_one v)
  map_mul' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul v (f i) (g i))
  map_add_le_max' x y := Germ.inductionOn₂ x y fun f g => by
    change Germ.map v (↑f + ↑g : Hyper K) ≤ max (Germ.map v (↑f : Hyper K)) (Germ.map v ↑g)
    rw [Germ.max_def]
    exact Germ.coe_le.mpr (Eventually.of_forall fun i => v.map_add (f i) (g i))

theorem val_const (v : Valuation K Γ) (x : K) :
    val v (Germ.const x) = Germ.const (v x) := rfl

theorem val_le (v : Valuation K Γ) (f g : ℕ → K) (r : ℕ → Γ) :
    val v ((f:Hyper K)-g) ≤ (r : Hyper Γ) ↔ ∀ᶠ n in U, v (f n - g n) ≤ r n :=
  Germ.coe_le

end Hyper
end AWC.Valued
