module

public import AWC.ResidueExtension
public import AWC.MixedSeed
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # The lifted field has the cardinality of the continuum -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Cardinal
variable {K : Type} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

theorem hyper_bound (A : Type) [Countable A] : #(Hyper A) ≤ 𝔠 := by
  have hs : Surjective (fun b : ℕ → A => (b : Hyper A)) := Hyper.repr
  apply (mk_le_of_surjective hs).trans
  rw [mk_arrow,lift_id,lift_id,mk_nat,← aleph0_power_aleph0]
  exact power_le_power_right mk_le_aleph0

def initial (t : K) (a : ℕ → Bool) (n : ℕ) : K :=
  ∑ i ∈ Finset.range n, if a i then t^i else 0

theorem digits (hs : Spherical v) {t : K} (hp : 0 < v t) (ht : v t < 1) (a : ℕ → Bool) :
    ∃ x : K, ∀ n : ℕ, v (x - initial t a n) ≤ v t ^ n := by
  have he (m n : ℕ) (hm : m ≤ n) : v (initial t a n - initial t a m) ≤ v t ^ m := by
    induction n,hm using Nat.le_induction with
    | base => rw [sub_self,map_zero]; exact zero_le
    | succ n hm ih =>
      rw [initial,Finset.sum_range_succ,add_sub_right_comm]
      apply v.map_add_le ih
      split
      · rw [map_pow]
        rcases hm.eq_or_lt with rfl | h
        · exact le_rfl
        exact (pow_lt_pow_right_of_lt_one₀ hp ht h).le
      rw [map_zero];exact zero_le
  obtain ⟨x,hx⟩ := hs (Set.range (fun n : ℕ => (initial t a n,v t ^ n))) (by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    rcases le_total n m with h | h
    · exact le_max_of_le_right (he n m h)
    rw [v.map_sub_swap]
    exact le_max_of_le_left (he m n h))
  exact ⟨x,fun n => hx _ ⟨n,rfl⟩⟩

theorem spherical_card (hs : Spherical v) {t : K} (hp : 0 < v t) (ht : v t < 1) :
    𝔠 ≤ #K := by
  choose x hx using digits hs hp ht
  have hi : Injective x := by
    intro a b hab
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have he : initial t a n = initial t b n := Finset.sum_congr rfl fun i hi => by
        rw [ih i (Finset.mem_range.mp hi)]
      have hl := v.map_sub_le (hx b (n+1)) (hab ▸ hx a (n+1) :
        v (x b - initial t a (n+1)) ≤ v t ^ (n+1))
      rw [sub_sub_sub_cancel_left,initial,initial,Finset.sum_range_succ,Finset.sum_range_succ,
        show (∑ i ∈ Finset.range n, if a i then t^i else 0) = _ from he] at hl
      have hn := (pow_lt_pow_right_of_lt_one₀ hp ht (Nat.lt_succ_self n)).not_ge
      cases ha : a n <;> cases hb : b n <;> try rfl
      all_goals exact (hn (by simpa [ha,hb,initial,map_pow] using hl)).elim
  simpa [mk_arrow,mk_bool,two_power_aleph0] using mk_le_of_injective hi

end AWC.Valued
