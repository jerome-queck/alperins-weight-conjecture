module

public import AWC.Weights
public import Mathlib.FieldTheory.Finite.Basic

/-! Divisibility from a rotation whose full turn is fixed-point free at p. -/

@[expose] public section
noncomputable section
namespace AWC
open MulAction Equiv Function

theorem period_dvd_card {X : Type*} [Finite X] {m : ℕ} (f : X → X)
    (hi : Injective f) (hp : ∀ x n, f^[n] x = x → m ∣ n) : m ∣ Nat.card X := by
  classical
  let σ := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  let P := Subgroup.zpowers (σ : Perm X)
  let g : P := ⟨σ, Subgroup.mem_zpowers _⟩
  have horbit (x : X) : m ∣ Nat.card (orbit P x) := by
    have := (stabilizer P x).pow_index_mem g
    rw [Nat.card_congr (orbitEquivQuotientStabilizer P x), ← Subgroup.index_eq_card]
    refine hp x _ ?_
    have h : ((σ : Perm X) ^ (stabilizer P x).index) x = x := mem_stabilizer_iff.mp this
    rw [Perm.coe_pow] at h
    exact h
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (orbitRel.Quotient P X)
  have he := orbit_sum (G := P) (fun _ : X => 1) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at he
  rw [Nat.card_eq_fintype_card, he]
  exact Finset.dvd_sum fun o _ => horbit _

theorem turn_dvd {X : Type*} [Finite X] {p : ℕ} [hp : Fact p.Prime] (s : ℕ) (f : X → X)
    (hi : Injective f) (ht : ∀ x r, f^[p^s*r] x = x → p ∣ r) :
    p^(s+1) ∣ Nat.card X := by
  apply period_dvd_card f hi
  intro x n hn
  by_cases h : n = 0
  · rw [h]; exact dvd_zero _
  let a := n.factorization p
  let r := n / p^a
  have he : p^a * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  rcases le_or_gt (s+1) a with hle | hlt
  · rw [← he]; exact dvd_mul_of_dvd_left (pow_dvd_pow p hle) _
  have hd : n ∣ p^s*r := by
    rw [← he]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega : a ≤ s)) r
  obtain ⟨q,hq⟩ := hd
  exfalso
  apply (Nat.not_dvd_ordCompl hp.out h)
  refine ht x r ?_
  rw [hq, Function.iterate_mul]
  exact Function.iterate_fixed hn _

end AWC
