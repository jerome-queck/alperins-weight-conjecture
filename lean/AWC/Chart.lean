module

public import AWC.UnitTimes

/-! # A fraction chart for a residue field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {K B S E Γ R : Type*} [Field K] [Field B] [Field S] [Field E] [CommRing R]
  [Algebra K B] [Algebra S E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {q : Reduction v S}

structure Chart (q : Reduction v S) (R B E : Type*) [CommRing R] [Field B] [Field E]
    [Algebra K B] [Algebra S E] where
  inc : R →+* B
  ev : R →+* E
  inj : Injective inc
  scalar : ∀ a, v a ≤ 1 → ∃ b, inc b = algebraMap K B a ∧ ev b = algebraMap S E (q.red a)
  factors : ∀ x : B, ∃ (a : K) (b c : R), ev b ≠ 0 ∧ ev c ≠ 0 ∧
    x = algebraMap K B a * (inc b / inc c)
  covers : ∀ t : E, ∃ b c : R, ev c ≠ 0 ∧ t = ev b / ev c

namespace Chart
variable (C : Chart q R B E)

def At (x : B) (t : E) : Prop :=
  ∃ b c : R, C.ev c ≠ 0 ∧ x = C.inc b / C.inc c ∧ t = C.ev b / C.ev c

theorem at_inc (b : R) : C.At (C.inc b) (C.ev b) :=
  ⟨b,1,by simp,by simp,by simp⟩

theorem at_scalar {a : K} (h : v a ≤ 1) : C.At (algebraMap K B a) (algebraMap S E (q.red a)) := by
  obtain ⟨b,he,hb⟩ := C.scalar _ h
  rw [← he,← hb]
  exact C.at_inc b

theorem at_zero : C.At 0 0 := by simpa using C.at_inc 0
theorem at_one : C.At 1 1 := by simpa using C.at_inc 1

variable {C} {x y : B} {s t : E}

theorem inc_ne {b : R} (h : C.ev b ≠ 0) : C.inc b ≠ 0 :=
  (map_ne_zero_iff _ C.inj).mpr (fun e => h (by rw [e,map_zero]))

theorem At.unique (h : C.At x s) (h' : C.At x t) : s = t := by
  obtain ⟨b,c,hc,rfl,rfl⟩ := h
  obtain ⟨d,e,he,hde,rfl⟩ := h'
  have hm : b*e = d*c := C.inj (by rw [map_mul,map_mul];exact
    (div_eq_div_iff (inc_ne hc) (inc_ne he)).mp hde)
  rw [div_eq_div_iff hc he,← map_mul,hm,map_mul]

theorem At.mul (h : C.At x s) (h' : C.At y t) : C.At (x*y) (s*t) := by
  obtain ⟨b,c,hc,rfl,rfl⟩ := h
  obtain ⟨d,e,he,rfl,rfl⟩ := h'
  refine ⟨b*d,c*e,by rw [map_mul];exact mul_ne_zero hc he,?_,?_⟩ <;>
    rw [map_mul,map_mul,div_mul_div_comm]

theorem At.add (h : C.At x s) (h' : C.At y t) : C.At (x+y) (s+t) := by
  obtain ⟨b,c,hc,rfl,rfl⟩ := h
  obtain ⟨d,e,he,rfl,rfl⟩ := h'
  refine ⟨b*e+c*d,c*e,by rw [map_mul];exact mul_ne_zero hc he,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (inc_ne hc) (inc_ne he)]
  · rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hc he]

theorem At.div (h : C.At x s) (h' : C.At y t) (ht : t ≠ 0) : C.At (x/y) (s/t) := by
  obtain ⟨b,c,hc,rfl,rfl⟩ := h'
  have hb : C.ev b ≠ 0 := fun e => ht (by rw [e,zero_div])
  rw [div_eq_mul_inv,div_eq_mul_inv s,inv_div,inv_div]
  exact h.mul ⟨c,b,hb,rfl,rfl⟩

theorem At.ne (h : C.At x s) (hs : s ≠ 0) : x ≠ 0 :=
  fun e => hs (h.unique (e.symm ▸ C.at_zero))

end Chart
end AWC.Valued
