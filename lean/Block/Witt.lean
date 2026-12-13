module

public import Block.TraceLift
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Complete

/-! # Detecting integer identities with Witt vectors -/

@[expose] public section
noncomputable section
namespace AWC.Block
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
theorem witt_charZero : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q hq he
  have h : (q : k) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (constantCoeff (p := p) (R := k)) he
  have heq := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((CharP.cast_eq_zero_iff k p q).mp h)
  exact WittVector.p_ne_zero p k (by rwa [← heq] at he)

theorem witt_separated {x : WittVector p k}
    (h : ∀ n : ℕ, (p : WittVector p k) ^ (n+1) ∣ x) : x = 0 := by
  ext n
  have hx := (mem_span_p_pow_iff_le_coeff_eq_zero x (n+1)).mp
    (Ideal.mem_span_singleton.mpr (h n)) n (Nat.lt_succ_self _)
  simpa using hx

theorem eq_of_witt_dvd (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    {x y : ℕ} (h : ∀ n : ℕ, (p : WittVector p k) ^ (n+1) ∣ x - (y : WittVector p k)) : x = y := by
  let _ := witt_charZero (p := p) (k := k)
  exact Nat.cast_injective (R := WittVector p k) (sub_eq_zero.mp (witt_separated h))

end AWC.Block
