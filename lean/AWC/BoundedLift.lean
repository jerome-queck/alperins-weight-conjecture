module

public import AWC.ReduceSums

/-!
# Simultaneous bounded representatives

An elementary rational function preserves residues where x is integral
and vanishes at all remaining valuations. The cubic exponent allows the
scalar to be chosen without any divisibility or density of the value group.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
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

end AWC.Valued
