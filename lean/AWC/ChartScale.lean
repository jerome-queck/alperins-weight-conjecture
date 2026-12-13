module

public import AWC.Chart

/-! # Comparing normalisations in the fraction chart -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {K B S E Γ R : Type*} [Field K] [Field B] [Field S] [Field E] [CommRing R]
  [Algebra K B] [Algebra S E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {q : Reduction v S}

namespace Chart
variable (C : Chart q R B E)

theorem factor (x : B) : ∃ (a : K) (y : B) (t : E),
    C.At y t ∧ t ≠ 0 ∧ x = algebraMap K B a * y := by
  obtain ⟨a,b,c,hb,hc,hx⟩ := C.factors x
  exact ⟨a,_,_,(C.at_inc b).div (C.at_inc c) hc,div_ne_zero hb hc,hx⟩

def size (x : B) : Γ := v (C.factor x).choose

theorem factor_size (x : B) : ∃ (a : K) (y : B) (t : E),
    C.At y t ∧ t ≠ 0 ∧ x = algebraMap K B a * y ∧ C.size x = v a := by
  obtain ⟨y,t,ht,hn,he⟩ := (C.factor x).choose_spec
  exact ⟨_,y,t,ht,hn,he,rfl⟩

variable {C} {x y : B} {a : K} {s t : E}

theorem At.scalar_le (h : C.At (algebraMap K B a) s) : v a ≤ 1 := by
  by_contra! ha
  have hn : a ≠ 0 := fun e => ha.not_ge (by simp [e])
  have he : v a⁻¹ < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ha
  have hc := h.mul (C.at_scalar he.le)
  rw [← map_mul,mul_inv_cancel₀ hn,map_one,(q.zero he.le).mpr he,map_zero,mul_zero] at hc
  exact zero_ne_one (hc.unique C.at_one)

theorem At.scalar_one (h : C.At (algebraMap K B a) s) (hs : s ≠ 0) : v a = 1 := by
  apply Reduction.unit (s:=q) h.scalar_le
  intro e
  exact hs ((h.unique (C.at_scalar h.scalar_le)).trans (by rw [e,map_zero]))

theorem At.scale (h : C.At y t) (ht : t ≠ 0) :
    C.size (algebraMap K B a * y) = v a := by
  obtain ⟨b,z,u,hz,hu,he,hb⟩ := C.factor_size (algebraMap K B a * y)
  rw [hb]
  by_cases ha : a = 0
  · rw [ha,map_zero,zero_mul,eq_comm,mul_eq_zero,map_eq_zero_iff _ (algebraMap K B).injective] at he
    rw [he.resolve_right (hz.ne hu),ha]
  have hi := h.div hz hu
  have hd : y/z = algebraMap K B (b/a) := by
    rw [map_div₀,div_eq_div_iff (hz.ne hu)
      ((map_ne_zero_iff _ (algebraMap K B).injective).mpr ha),mul_comm y,he]
  rw [hd] at hi
  have hh := hi.scalar_one (div_ne_zero ht hu)
  rwa [map_div₀,div_eq_one_iff_eq (v.ne_zero_iff.mpr ha)] at hh

theorem size_scalar (C : Chart q R B E) (a : K) : C.size (algebraMap K B a) = v a := by
  simpa using C.at_one.scale (a:=a) one_ne_zero

theorem At.le (h : C.At x s) : C.size x ≤ 1 := by
  obtain ⟨a,y,t,hy,ht,he,ha⟩ := C.factor_size x
  have hh := h.div hy ht
  rw [he,mul_div_cancel_right₀ _ (hy.ne ht)] at hh
  exact ha.trans_le hh.scalar_le

theorem At.zero (h : C.At x s) : s = 0 ↔ C.size x < 1 := by
  obtain ⟨a,y,t,hy,ht,he,ha⟩ := C.factor_size x
  have hv := ha.symm.trans_le h.le
  rw [he] at h
  rw [h.unique ((C.at_scalar hv).mul hy),ha,mul_eq_zero,
    map_eq_zero_iff _ (algebraMap S E).injective,or_iff_left ht,q.zero hv]

theorem has_at (h : C.size x ≤ 1) : ∃ s, C.At x s := by
  obtain ⟨a,y,t,hy,ht,he,ha⟩ := C.factor_size x
  rw [he]
  exact ⟨_,(C.at_scalar (ha.symm.trans_le h)).mul hy⟩

end Chart
end AWC.Valued
