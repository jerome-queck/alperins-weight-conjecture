module

public import Block.Singular

/-! # Vanishing of the nonidentity p-sections at the empty chain -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [Group G] [Finite G]
    [Fintype (Subgroup G)]

theorem cancel_center {R : Type*} [AddCommGroup R] {D B : Subgroup G}
    (hd : D ≠ ⊥) (hD : IsPGroup p D) (hn : B ≤ N D) (v : Subgroup G → Subgroup G → R) :
    Cancels p (fun P H => if D ≤ H then v (P ⊔ D) (H ⊓ B) else 0) := by
  choose w hw using fun P => lower_expansion (v P)
  let a (J P H : Subgroup G) :=
    if J ≤ B ∧ J ⊔ D ≤ H then w (P ⊔ D) J else 0
  have hc (J : Subgroup G) : Cancels p (a J) := by
    by_cases hj : J ≤ B
    · apply (cancel_single (fun P => w (P ⊔ D) J) hD hd
        (show D ≤ J ⊔ D from le_sup_right) (sup_le (hj.trans hn) le_normalizer)
        (by intro Q _; simp)).congr
      intro P H _
      simp [a,hj]
    exact cancel_zero.congr fun _ _ _ => by simp [a,hj]
  refine (cancel_sum a hc).congr ?_
  intro P H _
  by_cases hh : D ≤ H
  · simp only [hw,a,sup_le_iff,hh,and_true,le_inf_iff]
    exact Finset.sum_congr rfl fun J _ => by split <;> split <;> first | rfl | tauto
  simp [a,sup_le_iff,hh]

theorem cancel_singular (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (E : k[G]) (x : G) :
    Cancels p (fun P H => (Smass p E x P H : R)) := by
  by_cases ht : PElem p x ∧ x ≠ 1
  · have hd : zpowers x ≠ ⊥ := fun h => ht.2 (mem_bot.mp (h ▸ mem_zpowers x))
    have hn : Z x ≤ N (zpowers x) := (C_zpowers x).ge.trans (centralizer_le_normalizer _)
    apply (cancel_center hd (group_zpowers ht.1) hn (fun P H => (Lmass E P H : R))).congr
    intro P H _
    by_cases hx : x ∈ H
    · rw [ite_eq_left (zpowers_le.mpr hx),Smass,ite_eq_left ⟨ht.1,ht.2,hx⟩]
    rw [ite_eq_right (mt zpowers_le.mp hx),Smass,ite_eq_right (fun h => hx h.2.2),Nat.cast_zero]
  apply cancel_zero.congr
  intro P H _
  rw [Smass,ite_eq_right (fun h => ht ⟨h.1,h.2.1⟩),Nat.cast_zero]

theorem cancel_sections (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] (R : Type*) [CommRing R]
    {E : k[G]} (he : Central E) (hi : IsIdempotentElem E) :
    Cancels p (fun P H => (Kmass E P H : R) - Lmass E P H) := by
  let _ := Fintype.ofFinite G
  apply (cancel_sum (fun x P H => (Smass p E x P H : R)) (cancel_singular p R E)).congr
  intro P H h
  rw [section_at p he hi h,Nat.cast_add,Nat.cast_sum,add_sub_cancel_left]

end AWC.Block
