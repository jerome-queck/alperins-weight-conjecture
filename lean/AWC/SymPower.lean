-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Lucas

/-! # The orbit equation divided by its leading term -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Finset

section
variable {E L G : Type*} [Field E] [Field L] [Fintype G]

def sym (f : G → E) (k : ℕ) := ∑ t ∈ powersetCard k (univ : Finset G), ∏ i ∈ t, f i

@[simp] theorem sym_zero (f : G → E) : sym f 0 = 1 := by simp [sym]

theorem sym_perm (f : G → E) (e : G ≃ G) (k : ℕ) : sym (f ∘ e) k = sym f k := by
  unfold sym
  conv_rhs => rw [← map_univ_equiv e,powersetCard_map,sum_map]
  apply sum_congr rfl
  intro t _
  exact (prod_map t e.toEmbedding f).symm

theorem sym_map (f : G → E) (φ : E →+* L) (k : ℕ) :
    φ (sym f k) = sym (φ ∘ f) k := by
  simp [sym,map_sum,map_prod]

theorem sym_sum (f : G → E) (y : E) :
    ∑ k ∈ range (Fintype.card G + 1), sym f k * y^k = ∏ i, (1 + f i * y) := by
  rw [prod_one_add,sum_powerset,card_univ]
  apply sum_congr rfl
  intro k _
  rw [sym,sum_mul]
  apply sum_congr rfl
  intro t ht
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp ht).2]

def lowerTerms (G : Type*) [Fintype G] := (range (Fintype.card G + 1)).erase 0

theorem sym_root (f : G → E) {x : E} (hx : x ≠ 0) (hi : ∃ i, f i = x) :
    (∑ k ∈ lowerTerms G, sym f k * (-x⁻¹)^k) = -1 := by
  classical
  have he := sym_sum f (-x⁻¹)
  rw [← sum_erase_add _ _ (show 0 ∈ range (Fintype.card G + 1) by simp),
    sym_zero,pow_zero,mul_one] at he
  obtain ⟨i,hi⟩ := hi
  have hz : 1 + f i * -x⁻¹ = 0 := by rw [hi,mul_neg,mul_inv_cancel₀ hx,add_neg_cancel]
  exact eq_neg_of_add_eq_zero_left (he.trans (prod_eq_zero (mem_univ i) hz))

theorem sym_invariant [Group G] (ρ : G →* (E ≃+* E)) (x : E) (k : ℕ) (g : G) :
    ρ g (sym (fun i => ρ i x) k) = sym (fun i => ρ i x) k := by
  change (ρ g).toRingHom _ = _
  rw [sym_map]
  refine Eq.trans ?_ (sym_perm (fun i => ρ i x) (Equiv.mulLeft g) k)
  congr 1
  funext i
  change ρ g (ρ i x) = ρ (g*i) x
  rw [map_mul]; rfl

end

/-! ## Isolating a Frobenius power from a multiset with two possible values -/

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
