module

public import AWC.HyperBalls
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Relative valuation error and immediate extensions -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

variable {v : Valuation K Γ} {x y a b : K}

def Approx (v : Valuation K Γ) (x a : K) : Prop := v (a-x) < v x

namespace Approx

theorem refl (hx : x ≠ 0) : Approx v x x := by
  rw [Approx,sub_self,map_zero]; exact pos_of_ne_zero (v.ne_zero_iff.mpr hx)

theorem value (h : Approx v x a) : v a = v x := v.map_eq_of_sub_lt h

theorem pos (h : Approx v x a) : 0 < v x := zero_le.trans_lt h

theorem left (h : Approx v x a) : x ≠ 0 := v.ne_zero_iff.mp h.pos.ne'

theorem right (h : Approx v x a) : a ≠ 0 := v.ne_zero_iff.mp (h.value.trans_ne h.pos.ne')

theorem trans (ha : Approx v x a) (hb : Approx v a b) : Approx v x b := by
  have he := (v.map_add (b-a) (a-x)).trans_lt (max_lt (hb.trans_eq ha.value) ha)
  simpa only [Approx,sub_add_sub_cancel] using he

theorem mul (ha : Approx v x a) (hb : Approx v y b) : Approx v (x*y) (a*b) := by
  rw [Approx,show a*b-x*y = (a-x)*b+x*(b-y) from by ring,map_mul]
  apply (v.map_add _ _).trans_lt
  rw [map_mul,map_mul,hb.value]
  exact max_lt (mul_lt_mul_of_pos_right ha hb.pos) (mul_lt_mul_of_pos_left hb ha.pos)

theorem inv (ha : Approx v x a) : Approx v x⁻¹ a⁻¹ := by
  rw [Approx,inv_sub_inv ha.right ha.left,map_div₀,map_mul,v.map_sub_swap,
    map_inv₀,ha.value,div_lt_iff₀ (mul_pos ha.pos ha.pos),← mul_assoc,
    inv_mul_cancel₀ ha.pos.ne',one_mul]
  exact ha

theorem div (ha : Approx v x a) (hb : Approx v y b) : Approx v (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ha.mul hb.inv

theorem prod {I : Type*} (s : Multiset I) {f g : I → K}
    (h : ∀ i ∈ s, Approx v (f i) (g i)) :
    Approx v (s.map f).prod (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (refl (v := v) (one_ne_zero : (1:K) ≠ 0))
  | @cons i s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end Approx
end AWC.Valued
