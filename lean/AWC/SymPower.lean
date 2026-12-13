module

public import AWC.Symmetric
public import Mathlib.Data.Nat.Choose.Lucas

/-! # Isolating a Frobenius power from a multiset with two possible values -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Finset
variable {E L G : Type*} [Field E] [Field L] [Algebra E L] [Fintype G]

theorem sym_two {f : G → L} {x : L} (t : Finset G) (h : ∀ i ∈ t, f i = x)
    (h' : ∀ i ∉ t, f i = 0) (k : ℕ) :
    sym f k = t.card.choose k * x^k := by
  classical
  unfold sym
  rw [← sum_subset (powersetCard_mono (n := k) (subset_univ t))]
  · rw [← card_powersetCard,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro b hb
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hb
    rw [prod_congr rfl (fun i hi => h i (hs hi)),prod_const,he]
  · intro b hb hn
    obtain ⟨i,hi,ht⟩ := not_subset.mp (show ¬ b ⊆ t from fun hs =>
      hn (mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp hb).2⟩))
    exact prod_eq_zero hi (h' i ht)

theorem power_in_range {p : ℕ} [Fact p.Prime] [CharP E p] {f : G → L} {x : L}
    (hi : ∃ i, f i = x) (h : ∀ i, f i = x ∨ f i = 0)
    (hs : ∀ k, sym f k ∈ (algebraMap E L).range) :
    ∃ n : ℕ, x^(p^n) ∈ (algebraMap E L).range := by
  classical
  let t := univ.filter (fun i => f i = x)
  obtain ⟨i,hi⟩ := hi
  have ht : t.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨e,m,hn,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (card_pos.mpr ht).ne' p
    (Fact.out : p.Prime).ne_one
  have hc := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := e) (a := m) (b := 1) (p := p)
  rw [← hm,mul_one,Nat.choose_one_right] at hc
  have hn' : (t.card.choose (p^e) : E) ≠ 0 := fun he =>
    hn ((hc.dvd_iff (dvd_refl _)).mp ((CharP.cast_eq_zero_iff E p _).mp he))
  obtain ⟨b,hb⟩ := hs (p^e)
  rw [sym_two t (fun j hj => (mem_filter.mp hj).2)
    (fun j hj => (h j).resolve_left fun he => hj (mem_filter.mpr ⟨mem_univ _,he⟩))] at hb
  refine ⟨e,b / (t.card.choose (p^e) : E),?_⟩
  have hne := (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hn'
  rw [map_div₀,hb,← map_natCast (algebraMap E L),mul_div_cancel_left₀ _ hne]

end AWC.Curve
