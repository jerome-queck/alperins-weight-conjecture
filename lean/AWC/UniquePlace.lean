module

public import AWC.CrossBound

/-!
# Uniqueness of a prolongation by a section product test

Take a joint unit ball in a finite-dimensional space V in a field E.
Suppose its reduction splits across the prolongations. At each prolongation
i, suppose that the following multiplier test holds. If the residue of x
multiplies the reductions of V into reductions of the doubled pole space,
then that residue is already a reduction of V.

Only products with integral lifts are needed. A maximal off-diagonal
coordinate, divided by its size, would pass this test without reducing
into the single pole space. This gives a direct connectedness argument
without constructing a proper scheme over a valuation ring.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

def ProductTest (w : I → Valuation E Γ) (V : Submodule K E) : Prop :=
  ∀ (i : I) (x : V), w i x.val = 1 →
    (∀ y : V, Bounded w y.val → ∃ t : V, Bounded w t.val ∧
      w i (y.val - t.val) < 1 ∧ Bounded w (x.val * t.val)) →
    ∃ z : V, Bounded w z.val ∧ w i (x.val - z.val) < 1

namespace Coordinates
variable {label : A → I} (C : Coordinates v w V label)

theorem misses (i : I) (x : V) (h : w i x.val = 1)
    (hz : ∀ a, label a = i → C.f x a = 0) (z : V) (hb : Bounded w z.val) :
    1 ≤ w i (x.val - z.val) := by
  by_contra! hn
  have he : w i z.val = 1 := by
    rw [← h] at hn
    have he' := (w i).map_add_eq_of_lt_left (x := x.val) (y := -(x.val-z.val)) (by
      rwa [Valuation.map_neg])
    rwa [← sub_eq_add_neg, sub_sub_cancel,h] at he'
  obtain ⟨a,ha,hu⟩ := C.sees i z hb he
  have hle := C.small a (x-z)
  rw [map_sub, Pi.sub_apply, hz a ha, zero_sub, Valuation.map_neg, hu, ha] at hle
  exact hn.not_ge hle

include C in
theorem unique [Fintype I] [Fintype A] [Nonempty A] [FiniteDimensional K V]
    (hd : finrank K V = Fintype.card A) (ht : ProductTest w V) : Subsingleton I := by
  by_contra! hn
  have hf := C.bijective hd
  obtain ⟨i,x,hx,hpos,hb,hm⟩ := C.maximum hf
  obtain ⟨r,hr⟩ := C.onto (w i x.val)
  let u := r⁻¹ • x
  have hw (j : I) : w j u.val = (w i x.val)⁻¹ * w j x.val := by
    rw [show u.val = r⁻¹ • x.val from rfl,C.over.smul,map_inv₀,hr]
  have hi : w i u.val = 1 := by rw [hw, inv_mul_cancel₀ hpos]
  have hz (a : A) (ha : label a = i) : C.f u a = 0 := by simp [u,hx a ha]
  suffices ∀ y : V, Bounded w y.val → ∃ t : V, Bounded w t.val ∧
      w i (y.val - t.val) < 1 ∧ Bounded w (u.val * t.val) by
    obtain ⟨z,hz',hz''⟩ := ht i u hi this
    exact hz''.not_ge (C.misses i u hi hz z hz')
  intro y hy
  obtain ⟨t,ht',hs,hc⟩ := C.correct hf.2 i y hy
  refine ⟨t,ht',hc,fun j => ?_⟩
  rw [map_mul]
  by_cases he : i = j
  · rw [← he,hi,one_mul]
    exact ht' i
  rw [hw, mul_assoc, inv_mul_le_iff₀ (pos_of_ne_zero hpos), mul_one]
  exact (mul_le_mul_of_nonneg_right (hb j) zero_le).trans
    (by rw [one_mul]; exact hm i j he t ht' hs)

end Coordinates
end AWC.Valued
