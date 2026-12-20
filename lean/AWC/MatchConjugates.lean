-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.OrbitSections
public import AWC.SeparateValuations
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import AWC.ExtendValuation

/-! # Prolongations of a surjective valuation in a Galois extension form one orbit -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Function Curve
variable {B Y Γ : Type*} [Field B] [Field Y] [Algebra B Y] [FiniteDimensional B Y]
    [IsGalois B Y] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation B Γ} {w t : Valuation Y Γ}

open Finset

omit [FiniteDimensional B Y] [IsGalois B Y] [Algebra B Y] in
theorem sym_small {I : Type*} [Fintype I] {x : I → Y} (hx : ∀ i, w (x i) < 1)
    {k : ℕ} (hk : k ≠ 0) : w (sym x k) < 1 := by
  classical
  apply w.map_sum_lt one_ne_zero
  intro a ha
  obtain ⟨j,hj⟩ := card_pos.mp ((mem_powersetCard.mp ha).2.trans_gt (Nat.pos_of_ne_zero hk))
  rw [← mul_prod_erase a x hj,map_mul]
  exact (mul_le_of_le_one_right zero_le (prod_integral fun i _ => (hx i).le)).trans_lt (hx j)

theorem orbit_unit (hw : ∀ b, w (algebraMap B Y b) = u b)
    (ht : ∀ b, t (algebraMap B Y b) = u b) (x : Y) (hx : t x = 1) :
    ¬ ∀ g : Gal(Y/B), w (g x) < 1 := by
  classical
  let _ := Fintype.ofFinite Gal(Y/B)
  intro h
  have hn : x ≠ 0 := fun e => one_ne_zero (hx.symm.trans (by rw [e,map_zero]))
  have ha : t (-1) < 1 := by
    rw [← sym_root (conjugates B x) hn ⟨1,rfl⟩]
    apply t.map_sum_lt one_ne_zero
    intro k hk
    obtain ⟨b,hb⟩ := conjugate_exists (E := B) x k
    rw [map_mul,map_pow,Valuation.map_neg,map_inv₀,hx,inv_one,one_pow,mul_one,
      ← hb,ht,← hw,hb]
    exact sym_small (x := conjugates B x) h (mem_erase.mp hk).1
  simp at ha

theorem prolongation_orbit (ho : Surjective u)
    (hw : ∀ b, w (algebraMap B Y b) = u b)
    (ht : ∀ b, t (algebraMap B Y b) = u b) :
    ∃ g : Gal(Y/B), ∀ x, w (g x) = t x := by
  classical
  let f (g : Gal(Y/B)) := w.comap g.toRingEquiv.toRingHom
  let A := insert t (Set.range f)
  let _ : Finite A := (Set.finite_range f).insert t
  let _ := Fintype.ofFinite A
  let v : A → Valuation Y Γ := Subtype.val
  have he : Over u v := by
    rintro ⟨a,ha⟩ b
    rcases ha with rfl | ⟨g,rfl⟩
    · exact ht b
    · change w (g (algebraMap B Y b)) = _
      rw [g.commutes,hw]
  let i : A := ⟨t,Set.mem_insert _ _⟩
  obtain ⟨x,_,hx,hs⟩ := separate he ho Subtype.val_injective i univ
  by_contra hn
  apply orbit_unit hw ht x hx
  intro g
  let j : A := ⟨f g,Set.mem_insert_of_mem _ ⟨g,rfl⟩⟩
  apply hs j (mem_univ j)
  intro e
  have hj : f g = t := congrArg Subtype.val e.symm
  exact hn ⟨g,fun y => DFunLike.congr_fun hj y⟩

end

/-! ## A unit cannot have every conjugate strictly small at another prolongation -/

open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

theorem esymm_lt {s : Multiset L} (h : ∀ x ∈ s, w x < 1) {n : ℕ} (hn : 0 < n) :
    w (s.esymm n) < 1 := by
  have hprod (u : Multiset L) (hu : ∀ x ∈ u, w x < 1) (hne : 0 < u.card) : w u.prod < 1 := by
    induction u using Multiset.induction_on with
    | empty => simp at hne
    | cons a u ih =>
      rw [Multiset.prod_cons,map_mul]
      have he : w u.prod ≤ 1 := by
        rcases Nat.eq_zero_or_pos u.card with h₀ | hp
        · rw [Multiset.card_eq_zero.mp h₀,Multiset.prod_zero,map_one]
        exact (ih (fun x hx => hu x (Multiset.mem_cons_of_mem hx)) hp).le
      exact (mul_le_of_le_one_right zero_le he).trans_lt (hu _ (Multiset.mem_cons_self _ _))
  suffices ∀ r : Multiset L, (∀ x ∈ r, w x < 1) → w r.sum < 1 by
    apply this
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hle,he⟩ := Multiset.mem_powersetCard.mp hu
    exact hprod u (fun y hy => h _ (Multiset.mem_of_le hle hy)) (he ▸ hn)
  intro r hr
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.sum_cons]
    exact (w.map_add _ _).trans_lt (max_lt (hr _ (Multiset.mem_cons_self _ _))
      (ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))))

theorem orbit_unit_normal [Normal K L]
    (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a)) {x : L} (hx : t x = 1) :
    ¬ ∀ g : Gal(L/K), w (g x) < 1 := by
  classical
  intro h
  let f := minpoly K x
  have hi := Algebra.IsIntegral.isIntegral (R := K) x
  have hm := minpoly.monic hi
  let g := f.map (algebraMap K L)
  have hr (y : L) (hy : y ∈ g.roots) : w y < 1 := by
    have he := (mem_aroots.mp (show y ∈ f.aroots L from hy)).2
    obtain ⟨σ,rfl⟩ := (isConjRoot_of_aeval_eq_zero hi he).symm.exists_algEquiv
    exact h σ
  have hc (i : ℕ) (hi : i < f.natDegree) : t (algebraMap K L (f.coeff i)) < 1 := by
    have hd : i < g.natDegree := hi.trans_eq (hm.natDegree_map _).symm
    rw [← ht,← coeff_map,coeff_eq_esymm_roots_of_splits (show g.Splits from Normal.splits' x) hd.le,
      (hm.map _).leadingCoeff,one_mul,map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul]
    exact esymm_lt hr (Nat.sub_pos_of_lt hd)
  have he : aeval x f = 0 := minpoly.aeval K x
  rw [show f = _ from hm.as_sum,map_add,map_pow,aeval_X] at he
  have he' := eq_neg_of_add_eq_zero_right he
  have hh : t (aeval x (∑ i ∈ Finset.range f.natDegree, C (f.coeff i) * X ^ i)) < 1 := by
    rw [map_sum]
    apply t.map_sum_lt one_ne_zero
    intro i hmi
    rw [map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow,hx,one_pow,mul_one]
    exact hc i (Finset.mem_range.mp hmi)
  rw [he',Valuation.map_neg,map_pow,hx,one_pow] at hh
  exact lt_irrefl _ hh

/-! ## Simultaneous separation without a surjectivity assumption on values -/

section
variable [Algebra.IsAlgebraic K L]

theorem finite_conjugates (K : Type*) [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    (Set.range fun g : Gal(L/K) => g x).Finite := by
  apply ((minpoly K x).rootSet_finite L).subset
  rintro _ ⟨g,rfl⟩
  exact mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),
    by rw [aeval_algHom_apply,minpoly.aeval,map_zero]⟩

variable (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a))
include ht

theorem clip_conjugates {x : L} (hx : t x = 1) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧ (w (g x) ≠ 1 → w (g y) < 1) := by
  classical
  let s := (finite_conjugates K x).toFinset.filter (fun z => 1 < w z)
  have he (g : Gal(L/K)) (hg : 1 < w (g x)) : g x ∈ s :=
    Finset.mem_filter.mpr ⟨(finite_conjugates K x).mem_toFinset.mpr ⟨g,rfl⟩,hg⟩
  by_cases h : s.Nonempty
  · obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image s w h
    have hz' := (Finset.mem_filter.mp hz).2
    obtain ⟨n,c,hn,_,hc⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) z)
    let b := algebraMap K L c
    have hp := one_lt_pow₀ hz' hn.ne'
    have hb : w b⁻¹ < 1 := by rw [map_inv₀,← hc]; exact inv_lt_one_of_one_lt₀ hp
    have ht' : t b⁻¹ < 1 := by rwa [map_inv₀,← ht,← map_inv₀]
    refine ⟨x^n / (1+b⁻¹*(x^n)^3),?_,fun g => ?_⟩
    · have hh : t (x^n) = 1 := by rw [map_pow,hx,one_pow]
      exact (clip_small t ht' hh.le).1.trans hh
    rw [map_div₀,map_pow,map_add,map_one,map_mul,map_inv₀,g.commutes,map_pow,map_pow]
    rcases le_or_gt (w (g x)) 1 with h₁ | h₁
    · have hh : w (g x ^ n) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le h₁
      rw [(clip_small w hb hh).1]
      exact ⟨hh,fun hne => by rw [map_pow];exact pow_lt_one₀ zero_le (lt_of_le_of_ne h₁ hne) hn.ne'⟩
    have hh : 1 < w (g x ^ n) := by rw [map_pow];exact one_lt_pow₀ h₁ hn.ne'
    have hh' : 1 ≤ w b⁻¹ * w (g x ^ n) := by
      rw [map_inv₀,← hc,map_pow,le_inv_mul_iff₀ (zero_lt_one.trans hp),mul_one]
      exact pow_le_pow_left₀ zero_le (hmin _ (he g h₁)) _
    exact ⟨(clip_large w hh hh').le,fun _ => clip_large w hh hh'⟩
  refine ⟨x,hx,fun g => ?_⟩
  have hh := le_of_not_gt fun e => h ⟨_,he g e⟩
  exact ⟨hh,lt_of_le_of_ne hh⟩

end

/-! ## Matching any finite set of values by a single conjugation -/

variable [Normal K L] (ht : ∀ a, w (algebraMap K L a) = t (algebraMap K L a))
include ht

theorem test_value (x : L) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧ (w (g x) ≠ t x → w (g y) < 1) := by
  by_cases h : x = 0
  · exact ⟨1,by simp,by simp [h]⟩
  obtain ⟨n,c,hn,_,hc⟩ := t.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  let b := algebraMap K L c
  have hb : t b ≠ 0 := hc ▸ pow_ne_zero n (t.ne_zero_iff.mpr h)
  have hx : t (x^n / b) = 1 := by rw [map_div₀,map_pow,hc,div_self hb]
  obtain ⟨y,hy,ha⟩ := clip_conjugates ht hx
  refine ⟨y,hy,fun g => ⟨(ha g).1,fun he => (ha g).2 ?_⟩⟩
  rw [map_div₀,map_pow,g.commutes,map_div₀,map_pow,ht]
  intro e
  exact he ((pow_left_inj₀ zero_le zero_le hn.ne').mp ((div_eq_one_iff_eq hb).mp e |>.trans hc.symm))

theorem test_values (s : Finset L) :
    ∃ y : L, t y = 1 ∧ ∀ g : Gal(L/K), w (g y) ≤ 1 ∧
      ∀ x ∈ s, w (g x) ≠ t x → w (g y) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨y,hy,ha⟩ := ih
    obtain ⟨z,hz,hb⟩ := test_value ht a
    refine ⟨y*z,by rw [map_mul,hy,hz,mul_one],fun g => ?_⟩
    rw [map_mul,map_mul]
    have h₁ := mul_le_of_le_one_left (zero_le (a := w (g z))) (ha g).1
    have h₂ := mul_le_of_le_one_right (zero_le (a := w (g y))) (hb g).1
    refine ⟨h₂.trans (ha g).1,fun x hx he => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact h₁.trans_lt ((hb g).2 he)
    exact h₂.trans_lt ((ha g).2 x h he)

theorem match_conjugates (s : Finset L) :
    ∃ g : Gal(L/K), ∀ x ∈ s, w (g x) = t x := by
  obtain ⟨y,hy,hg⟩ := test_values ht s
  obtain ⟨g,he⟩ := not_forall.mp (orbit_unit_normal ht hy)
  exact ⟨g,fun x hx => by_contra fun h => he ((hg g).2 _ hx h)⟩

end AWC.Valued
