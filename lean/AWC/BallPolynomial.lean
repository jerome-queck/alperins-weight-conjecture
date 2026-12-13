module

public import AWC.StrictApproximation

/-! # Approximation of a polynomial by its value at a ball centre -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial IntermediateField
variable {K L Γ I : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}


def Inside (v : Valuation L Γ) (a : I → K) (r : I → Γ) (x : L) : Prop :=
  ∀ i, v (x - algebraMap K L (a i)) ≤ r i

variable {a : I → K} {r : I → Γ} {x : L} [Nonempty I]

theorem Inside.far (hx : Inside v a r x) (s : Multiset L)
    (h : ∀ b ∈ s, ¬ Inside v a r b) :
    ∃ i, ∀ b ∈ s, r i < v (x-b) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | @cons b s ih =>
    obtain ⟨i,hi⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    obtain ⟨j,hj⟩ := not_forall.mp (h b (Multiset.mem_cons_self _ _))
    have he : r j < v (x-b) := by
      have hh := v.map_sub_eq_of_lt_right ((hx j).trans_lt (lt_of_not_ge hj))
      rw [sub_sub_sub_cancel_right] at hh
      exact (lt_of_not_ge hj).trans_eq hh.symm
    obtain ⟨k,hk,hk'⟩ : ∃ k, r k ≤ r i ∧ r k ≤ r j :=
      (le_total (r i) (r j)).elim (fun h => ⟨i,le_rfl,h⟩) fun h => ⟨j,h,le_rfl⟩
    exact ⟨k,fun z hz => (Multiset.mem_cons.mp hz).elim
      (fun e => e.symm ▸ hk'.trans_lt he) (fun hz => hk.trans_lt (hi z hz))⟩

theorem Inside.approx_eval [IsAlgClosed L] (hx : Inside v a r x) {f : K[X]}
    (hf : f ≠ 0) (h : ∀ z, Inside v a r z → aeval z f ≠ 0) :
    ∃ c : K, Approx v (aeval x f) (algebraMap K L c) := by
  let g := f.map (algebraMap K L)
  have hg : g ≠ 0 := Polynomial.map_ne_zero hf
  have hh (b : L) (hb : b ∈ g.roots) : ¬ Inside v a r b := by
    intro he
    apply h b he
    rw [← eval_map_algebraMap]
    exact (mem_roots hg).mp hb
  obtain ⟨i,hi⟩ := hx.far _ hh
  refine ⟨aeval (a i) f,?_⟩
  rw [← aeval_algebraMap_apply L,← eval_map_algebraMap,← eval_map_algebraMap,
    (IsAlgClosed.splits g).eval_eq_prod_roots,(IsAlgClosed.splits g).eval_eq_prod_roots]
  apply (Approx.refl (leadingCoeff_ne_zero.mpr hg)).mul
  apply Approx.prod
  intro b hb
  rw [Approx,sub_sub_sub_cancel_right,v.map_sub_swap]
  exact (hx i).trans_lt (hi b hb)

end AWC.Valued
