-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.IndexDivisor
public import AWC.UnitTimes

/-! # A fraction chart for a residue field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {K B S E Γ R : Type*} [Field K] [Field B] [Field S] [Field E] [CommRing R]
  [Algebra K B] [Algebra S E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {q : Reduction v S}

section
section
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

end

/-! ## Comparing normalisations in the fraction chart -/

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

end

/-! ## Extending a valuation with a specified residue field from a fraction chart -/

section
namespace Chart
variable (C : Chart q R B E)

theorem size_zero : C.size 0 = 0 := by simpa using C.size_scalar 0
theorem size_one : C.size 1 = 1 := by simpa using C.size_scalar 1

theorem size_mul (x y : B) : C.size (x*y) = C.size x * C.size y := by
  obtain ⟨a,u,s,h₁,hs,hx,ha⟩ := C.factor_size x
  obtain ⟨b,z,t,h₂,ht,hy,hb⟩ := C.factor_size y
  rw [ha,hb,hx,hy,mul_mul_mul_comm,← map_mul,← map_mul]
  exact (h₁.mul h₂).scale (mul_ne_zero hs ht)

theorem size_ne {x : B} (hx : x ≠ 0) : C.size x ≠ 0 := by
  intro h
  have e := C.size_mul x x⁻¹
  rw [mul_inv_cancel₀ hx,C.size_one,h,zero_mul] at e
  exact one_ne_zero e

theorem size_div (x y : B) (hy : y ≠ 0) : C.size (x/y) = C.size x / C.size y := by
  rw [eq_div_iff (C.size_ne hy),← C.size_mul,div_mul_cancel₀ _ hy]

theorem size_add_le {x y : B} (h : C.size x ≤ C.size y) : C.size (x+y) ≤ C.size y := by
  by_cases hy : y = 0
  · rwa [hy,add_zero,← hy]
  have hp := pos_of_ne_zero (C.size_ne hy)
  obtain ⟨t,ht⟩ := has_at (C:=C) (x:=x/y) (by rw [C.size_div _ _ hy,div_le_one₀ hp];exact h)
  have he := (ht.add C.at_one).le
  rw [← div_self hy,← add_div,C.size_div _ _ hy,div_le_one₀ hp] at he
  exact he

def val : Valuation B Γ where
  toFun := C.size
  map_zero' := C.size_zero
  map_one' := C.size_one
  map_mul' := C.size_mul
  map_add_le_max' x y := by
    rcases le_total (C.size x) (C.size y) with h|h
    · exact (C.size_add_le h).trans (le_max_right _ _)
    · rw [add_comm];exact (C.size_add_le h).trans (le_max_left _ _)

def result (x : B) : E := by
  classical
  exact if h : C.size x ≤ 1 then (has_at h).choose else 0

theorem graph {x : B} (h : C.val x ≤ 1) : C.At x (C.result x) := by
  change C.size x ≤ 1 at h
  rw [result,dite_eq_left h]
  exact (has_at h).choose_spec

def reduction : Reduction C.val E where
  red := C.result
  add hx hy := (C.graph (C.val.map_add_le hx hy)).unique ((C.graph hx).add (C.graph hy))
  mul hx hy := ((C.graph hx).mul (C.graph hy)).unique
      (C.graph ((C.graph hx).mul (C.graph hy)).le) |>.symm
  zero hx := (C.graph hx).zero
  one := (C.graph C.at_one.le).unique C.at_one
  onto t := by
    obtain ⟨b,c,hc,rfl⟩ := C.covers t
    have h := (C.at_inc b).div (C.at_inc c) hc
    exact ⟨_,h.le,(C.graph h.le).unique h⟩

theorem prolongation : Prolongation q C.reduction where
  over := C.size_scalar
  restrict _ hx := (C.graph (C.at_scalar hx).le).unique (C.at_scalar hx)

end Chart

end

/-! ## Testing a lift of a field automorphism on a set of ring generators -/

namespace Chart
variable (C : Chart q R B E)

variable {σ : B ≃+* B} {ρ : E ≃+* E} {β : K ≃+* K}

theorem at_iff {x : B} {t : E} : C.At x t ↔ C.val x ≤ 1 ∧ C.reduction.red x = t := by
  constructor
  · exact fun h => ⟨h.le,(C.graph h.le).unique h⟩
  rintro ⟨h,rfl⟩; exact C.graph h

theorem motion (hσ : Curve.Extends σ β) (hv : ∀ x, v (β x) = v x)
    (h : ∀ b : R, C.At (σ (C.inc b)) (ρ (C.ev b))) :
    Lifts C.reduction σ ρ := by
  have ht {x : B} {s : E} (hx : C.At x s) : C.At (σ x) (ρ s) := by
    obtain ⟨b,c,hc,rfl,rfl⟩ := hx
    rw [map_div₀,map_div₀]
    exact (h b).div (h c) ((map_ne_zero_iff ρ ρ.injective).mpr hc)
  constructor
  · intro x
    obtain ⟨a,y,t,hy,hn,rfl⟩ := C.factor x
    rw [map_mul,hσ]
    exact ((ht hy).scale ((map_ne_zero_iff _ ρ.injective).mpr hn)).trans
      ((hv a).trans (hy.scale hn).symm)
  · intro x hx
    exact (C.at_iff.mp (ht (C.graph hx))).2.symm

theorem at_pow {x : B} {t : E} (h : C.At x t) (n : ℕ) : C.At (x^n) (t^n) := by
  induction n with
  | zero => simp only [pow_zero];exact C.at_one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

end Chart

end AWC.Valued
