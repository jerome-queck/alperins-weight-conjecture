module

public import AWC.SectionComparison
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

/-! # The orbit equation divided by its leading term -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Finset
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

end AWC.Curve
