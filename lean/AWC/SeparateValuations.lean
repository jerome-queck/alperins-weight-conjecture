-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.RankReduction
public import AWC.SymPower

/-! # Reduction of elementary symmetric expressions -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Finset
variable {E L Γ ι : Type*} [Field E] [Field L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation E Γ}

theorem prod_integral {t : Finset ι} {f : ι → E} (h : ∀ i ∈ t, v (f i) ≤ 1) :
    v (∏ i ∈ t, f i) ≤ 1 := by
  rw [map_prod]
  exact prod_le_one h

namespace Reduction
variable (r : Reduction v L) {t : Finset ι} {f : ι → E}

theorem sum (h : ∀ i ∈ t, v (f i) ≤ 1) :
    r.red (∑ i ∈ t, f i) = ∑ i ∈ t, r.red (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht (j) (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,r.add (h _ (Finset.mem_insert_self _ _))
      (v.map_sum_le ht),ih ht]

theorem prod (h : ∀ i ∈ t, v (f i) ≤ 1) :
    r.red (∏ i ∈ t, f i) = ∏ i ∈ t, r.red (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [r.one]
  | @insert i t hi ih =>
    have ht (j) (hj : j ∈ t) := h j (Finset.mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,r.mul (h _ (Finset.mem_insert_self _ _))
      (prod_integral ht),ih ht]

end Reduction

open Curve
variable [Fintype ι] {f : ι → E}

theorem sym_integral (h : ∀ i, v (f i) ≤ 1) (n : ℕ) : v (sym f n) ≤ 1 :=
  v.map_sum_le fun _ _ => prod_integral fun i _ => h i

theorem Reduction.sym (r : Reduction v L) (h : ∀ i, v (f i) ≤ 1) (n : ℕ) :
    r.red (Curve.sym f n) = Curve.sym (r.red ∘ f) n := by
  unfold Curve.sym
  rw [r.sum (fun t _ => prod_integral (fun i _ => h i))]
  exact sum_congr rfl fun t _ => r.prod (fun i _ => h i)

end

/-!
## Simultaneous bounded representatives

An elementary rational function preserves residues where x is integral
and vanishes at all remaining valuations. The cubic exponent allows the
scalar to be chosen without any divisibility or density of the value group.
-/

open Module Function
variable {K Γ E I : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : I → Valuation E Γ}

theorem clip_small (u : Valuation E Γ) {a x : E} (ha : u a < 1) (hx : u x ≤ 1) :
    u (x / (1+a*x^3)) = u x ∧ u (x - x / (1+a*x^3)) < 1 := by
  have hu : u (a*x^3) < 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt ha
  have hd : u (1+a*x^3) = 1 := (u.map_add_eq_of_lt_left (hu.trans_eq (map_one u).symm)).trans
    (map_one u)
  have hn : 1+a*x^3 ≠ 0 := by
    intro he
    rw [he,map_zero] at hd
    exact zero_ne_one hd
  constructor
  · rw [map_div₀,hd,div_one]
  · rw [sub_div' hn,show x * (1 + a * x ^ 3) - x = x*(a*x^3) by ring,
      map_div₀,hd,div_one,map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt hu

theorem clip_large (u : Valuation E Γ) {a x : E} (hx : 1 < u x) (ha : 1 ≤ u a * u x) :
    u (x / (1+a*x^3)) < 1 := by
  have hp : 0 < u x := zero_lt_one.trans hx
  have ht : u x < u (a*x^3) := by
    rw [map_mul,map_pow,show (3:ℕ) = 1+2 from rfl,pow_add,pow_one,← mul_assoc]
    exact (show u x < u x ^ 2 by rw [sq]; exact lt_mul_of_one_lt_right hp hx).trans_le
      (le_mul_of_one_le_left zero_le ha)
  have hd := u.map_add_eq_of_lt_right (x := 1) (y := a*x^3) (by rw [map_one]; exact hx.trans ht)
  rw [map_div₀,hd]
  exact (div_lt_one₀ (hp.trans ht)).mpr ht

theorem bounded_lift [Fintype I] (hw : Over v w) (ho : Surjective v) (x : E) :
    ∃ y : E, Bounded w y ∧
      (∀ i, w i x ≤ 1 → w i (x-y) < 1) ∧ (∀ i, w i x ≠ 1 → w i y < 1) := by
  classical
  let s := Finset.univ.filter (fun i => 1 < w i x)
  by_cases h : s.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun i => w i x) h
    have hp := (Finset.mem_filter.mp hj).2
    have ht := zero_lt_one.trans hp
    obtain ⟨c,hc⟩ := ho ((w j x)⁻¹)
    let a := algebraMap K E c
    have hs (i : I) (hi : w i x ≤ 1) := clip_small (w i) (a := a)
      (by rw [show a = algebraMap K E c from rfl,hw i,hc]; exact (inv_lt_one₀ ht).mpr hp) hi
    have hl (i : I) (hi : 1 < w i x) : w i (x / (1+a*x^3)) < 1 := by
      apply clip_large _ hi
      rw [show a = algebraMap K E c from rfl,hw i,hc,le_inv_mul_iff₀ ht,mul_one]
      exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    refine ⟨_,fun i => ?_,fun i hi => (hs i hi).2,fun i hi => ?_⟩
    · exact (le_or_gt (w i x) 1).elim (fun hi => (hs i hi).1.trans_le hi) (fun hi => (hl i hi).le)
    · exact hi.lt_or_gt.elim (fun h => (hs i h.le).1.trans_lt h) (hl i)
  · have hh (i : I) : w i x ≤ 1 := le_of_not_gt fun hi =>
      h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact ⟨x,hh,fun i _ => by simp,fun i hi => lt_of_le_of_ne (hh i) hi⟩

/-! ## Separating distinct prolongations of a surjective valuation -/

variable [Fintype I] (hw : Over v w) (ho : Surjective v) (hd : Injective w)
include hw ho hd

theorem separate_pair {i j : I} (h : i ≠ j) :
    ∃ y : E, Bounded w y ∧ w i y = 1 ∧ w j y < 1 := by
  have hn : ∃ x, w i x ≠ w j x := by
    by_contra! hx
    exact h (hd (Valuation.ext hx))
  obtain ⟨x,hx⟩ := hn
  have ht : w i x ≠ 0 := fun he => hx (by rw [(w i).zero_iff.mp he,map_zero,map_zero])
  obtain ⟨c,hc⟩ := ho ((w i x)⁻¹)
  have hi : w i (c • x) = 1 := by rw [hw.smul,hc,inv_mul_cancel₀ ht]
  have hj : w j (c • x) ≠ 1 := by
    rw [hw.smul,hc]
    intro he
    exact hx (mul_left_cancel₀ (inv_ne_zero ht) ((inv_mul_cancel₀ ht).trans he.symm))
  obtain ⟨y,hy,hz,hsmall⟩ := bounded_lift hw ho (c • x)
  refine ⟨y,hy,?_,hsmall j hj⟩
  have he := (w i).map_add_eq_of_lt_left (x := c • x) (y := -(c • x-y)) (by
    rw [Valuation.map_neg]; exact (hz i hi.le).trans_eq hi.symm)
  rwa [← sub_eq_add_neg,sub_sub_cancel,hi] at he

theorem separate (i : I) (s : Finset I) :
    ∃ y : E, Bounded w y ∧ w i y = 1 ∧ ∀ j ∈ s, i ≠ j → w j y < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ => (map_one _).le,map_one _,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨y,hy,hi,hys⟩ := ih
    by_cases he : i = j
    · refine ⟨y,hy,hi,?_⟩
      intro t ht hn
      exact hys t ((Finset.mem_insert.mp ht).resolve_left (fun h => hn (he.trans h.symm))) hn
    obtain ⟨z,hz,hzi,hzj⟩ := separate_pair hw ho hd he
    refine ⟨y*z,fun t => ?_,by rw [map_mul,hi,hzi,one_mul],?_⟩
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hz t)).trans (hy t)
    · intro t ht hn
      rw [map_mul]
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (mul_le_of_le_one_left zero_le (hy _)).trans_lt hzj
      · exact (mul_le_of_le_one_right zero_le (hz _)).trans_lt (hys _ ht hn)

end AWC.Valued
