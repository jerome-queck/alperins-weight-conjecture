module

public import AWC.ProlongationOrbit
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! # A unit cannot have every conjugate strictly small at another prolongation -/

@[expose] public section
noncomputable section
namespace AWC.Valued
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

end AWC.Valued
