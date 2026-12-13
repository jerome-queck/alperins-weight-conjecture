module

public import AWC.ResidueAction
public import Mathlib.GroupTheory.PGroup

/-! # The kernel of a residue action in residue characteristic p -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function
variable {K E k L Γ : Type*} [Field K] [Field E] [Algebra K E]
    [Field k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Valuation E Γ}


theorem trace_difference (g : Gal(E/K)) (x : E) {m : ℕ} (hg : g^m = 1) (c : K) :
    ∑ i ∈ Finset.range m, (g^i) (c • (g x - x)) = 0 := by
  have h (i : ℕ) : (g^i) (c • (g x - x)) = c • ((g^(i+1)) x - (g^i) x) := by
    rw [map_smul,map_sub,pow_succ,AlgEquiv.mul_apply]
  simp only [h,← Finset.smul_sum]
  rw [Finset.sum_range_sub (fun j => (g^j) x),hg,pow_zero,sub_self,smul_zero]

namespace Prolongation
variable {r : Reduction v k} {s : Reduction u L} (P : Prolongation r s)
    (hall : ∀ g : Gal(E/K), Preserves u g) (ho : Surjective v) {p : ℕ} [CharP L p]
include ho

theorem prime_to_char {g : Gal(E/K)} (h : g ∈ (P.action hall).ker)
    {m : ℕ} (hm : ¬ p ∣ m) (hg : g^m = 1) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  change g x = x
  by_contra hx
  have hn : u (g x - x) ≠ 0 := fun he => hx (sub_eq_zero.mp (u.zero_iff.mp he))
  obtain ⟨c,hc⟩ := ho (u (g x - x))⁻¹
  let y := c • (g x - x)
  have hy : u y = 1 := by
    rw [show y = c • (g x - x) from rfl,Algebra.smul_def,map_mul,P.over,hc,inv_mul_cancel₀ hn]
  have hred (i : ℕ) : s.red ((g^i) y) = s.red y := by
    have he : (P.action hall) (g^i) = 1 := by
      rw [map_pow,MonoidHom.mem_ker.mp h,one_pow]
    rw [← P.act_red (hall (g^i)) hy.le]
    change (P.action hall) (g^i) _ = _
    rw [he]; rfl
  have hs : s.red (∑ i ∈ Finset.range m, (g^i) y) = 0 := by
    rw [trace_difference _ _ hg,s.at_zero]
  rw [s.sum (fun i _ => by rw [hall (g^i),hy])] at hs
  simp only [hred,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hn' : s.red y ≠ 0 := fun hh => hy.not_lt ((s.zero hy.le).mp hh)
  exact hm ((CharP.cast_eq_zero_iff L p _).mp ((mul_eq_zero.mp hs).resolve_right hn'))

theorem p_kernel [Fact p.Prime] [FiniteDimensional K E] :
    IsPGroup p (P.action hall).ker := by
  intro g
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g.val).ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨e,Subtype.ext ?_⟩
  change g.val ^ (p^e) = 1
  exact P.prime_to_char hall ho ((P.action hall).ker.pow_mem g.property _) hm
    (by rw [← pow_mul,← he,pow_orderOf_eq_one])

end Prolongation
end AWC.Valued
