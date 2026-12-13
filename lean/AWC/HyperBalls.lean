module

public import AWC.UltraClosed
public import Mathlib.Order.Filter.AtTopBot.Finite

/-! # Countable families of nested balls have a point in the ultrapower -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

namespace Hyper

theorem diagonal (p : ℕ → ℕ → K → Prop)
    (h : ∀ k, ∀ᶠ n in U, ∃ x, ∀ i < k, p i n x) :
    ∃ x : ℕ → K, ∀ i, ∀ᶠ n in U, p i n (x n) := by
  classical
  let q := fun n k => ∃ x, ∀ i < k, p i n x
  let d := fun n => Nat.findGreatest (q n) n
  have hd (n : ℕ) : q n (d n) :=
    Nat.findGreatest_spec (Nat.zero_le n) ⟨0,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  choose x hx using hd
  refine ⟨x,fun i => ?_⟩
  have hu : U ≤ (atTop : Filter ℕ) := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  filter_upwards [(eventually_ge_atTop (i+1)).filter_mono hu,h (i+1)] with n hn hq
  exact hx n i (Nat.le_findGreatest (P := q n) hn hq)

theorem intersect_sequence (v : Valuation K Γ) (a : ℕ → Hyper K) (r : ℕ → Hyper Γ)
    (h : ∀ i j, val v (a i - a j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, val v (x - a i) ≤ r i := by
  choose b hb using fun i => repr (a i)
  choose t ht using fun i => repr (r i)
  have ha (i j : ℕ) : ∀ᶠ n in U, v (b i n - b j n) ≤ max (t i n) (t j n) := by
    have he := h i j
    rw [← hb i,← hb j,← ht i,← ht j,Germ.max_def] at he
    exact (val_le v (b i) (b j) (fun n => max (t i n) (t j n))).mp he
  have hd (k : ℕ) : ∀ᶠ n in U, ∃ x, ∀ i < k, v (x - b i n) ≤ t i n := by
    have he : ∀ᶠ n in U, ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
        v (b i n - b j n) ≤ max (t i n) (t j n) := by
      apply (eventually_all_finset _).mpr
      exact fun i _ => (eventually_all_finset _).mpr (fun j _ => ha i j)
    filter_upwards [he] with n hn
    rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨0,by simp⟩
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (Finset.range k) (fun i => t i n)
      ⟨0,Finset.mem_range.mpr hk⟩
    exact ⟨b i n,fun j hj => (hn i hi j (Finset.mem_range.mpr hj)).trans_eq
      (max_eq_right (hm j (Finset.mem_range.mpr hj)))⟩
  obtain ⟨x,hx⟩ := diagonal (fun i n x => v (x-b i n) ≤ t i n) hd
  exact ⟨x,fun i => by rw [← hb i,← ht i];exact (val_le v x (b i) (t i)).mpr (hx i)⟩

theorem intersect {I : Type*} [Countable I] (v : Valuation K Γ)
    (a : I → Hyper K) (r : I → Hyper Γ)
    (h : ∀ i j, val v (a i - a j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, val v (x - a i) ≤ r i := by
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨0,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    obtain ⟨x,hx⟩ := intersect_sequence v (a ∘ f) (r ∘ f) (fun i j => h _ _)
    exact ⟨x,fun i => by obtain ⟨j,rfl⟩ := hf i;exact hx j⟩

end Hyper
end AWC.Valued
