module

public import AWC.UltraValue
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Algebraic closedness of the ambient ultrapower -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

namespace Hyper
open Polynomial

theorem root_coefficients [IsAlgClosed K] (a : ℕ → K) {d : ℕ} (hd : 0 < d) (ha : a d = 1) :
    ∃ x : K, ∑ i ∈ Finset.range (d+1), a i * x^i = 0 := by
  let q := ∑ i ∈ Finset.range (d+1), C (a i) * X^i
  have hq : q.coeff d ≠ 0 := by
    simp [q,ha]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root q (natDegree_pos_iff_degree_pos.mp
    (hd.trans_le (le_natDegree_of_ne_zero hq))).ne'
  exact ⟨x,by simpa [IsRoot,q,eval_finsetSum] using hx⟩

scoped instance algClosed [IsAlgClosed K] : IsAlgClosed (Hyper K) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  choose a ha using fun i => repr (p.coeff i)
  let d := p.natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have he : ∀ᶠ n in U, a d n = 1 := Germ.coe_eq.mp ((ha d).trans hm.coeff_natDegree)
  have hx : ∀ n, ∃ x : K, a d n = 1 → ∑ i ∈ Finset.range (d+1), a i n * x^i = 0 := by
    intro n
    by_cases h : a d n = 1
    · obtain ⟨x,hx⟩ := root_coefficients (fun i => a i n) hd h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose x hx using hx
  let g := Germ.coeRingHom (R := K) U
  have hz : g (∑ i ∈ Finset.range (d+1), a i * x^i) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [he] with n hn
    simpa only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply] using hx n hn
  rw [map_sum] at hz
  simp only [map_mul,map_pow,show ∀ i, g (a i) = p.coeff i from ha] at hz
  exact ⟨g x,by rw [eval_eq_sum_range]; exact hz⟩

end Hyper
end AWC.Valued
