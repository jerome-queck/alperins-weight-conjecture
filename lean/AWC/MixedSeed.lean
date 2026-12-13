module

public import AWC.HyperResidue
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Cardinality

/-! # A countable algebraically closed field of mixed characteristic -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function IntermediateField Filter
universe u
variable {A : Type u} {Γ κ : Type*} [Field A] [Field κ]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation A Γ}

open Cardinal Valuation.HasExtension

theorem closed_values [IsAlgClosed A] (v : Valuation A Γ) : RootClosed v := by
  intro b n hn
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  exact ⟨c,by rw [← map_pow,hc]⟩

theorem Reduction.charP (r : Reduction v κ) {p : ℕ} [Fact p.Prime] (h : v p < 1) :
    CharP κ p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast r.hom]
  apply (r.zero _).mpr
  · simpa using h
  · exact (p : v.valuationSubring).property

theorem countable_algebraic (K L : Type u) [Field K] [Field L] [Countable K]
    [Algebra K L] [Algebra.IsAlgebraic K L] : Countable L :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans
    (max_le mk_le_aleph0 le_rfl))

theorem padic_seed (p : ℕ) [Fact p.Prime] :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (_ : Countable Γ)
      (v : Valuation (AlgebraicClosure ℚ) Γ),
      Surjective v ∧ RootClosed v ∧ v p < 1 ∧
      Countable (Reduction.Residue v) ∧ IsAlgClosed (Reduction.Residue v) ∧
      CharP (Reduction.Residue v) p := by
  let A := AlgebraicClosure ℚ
  let _ := countable_algebraic ℚ A
  obtain ⟨R,hr⟩ := extend_ring (Rat.padicValuation p) A
  let v := R.valuation
  let r := Reduction.canonical v
  have hp : v p < 1 := by
    rw [← map_natCast (algebraMap ℚ A),val_map_lt_one_iff (Rat.padicValuation p) v,
      Rat.padicValuation_self,WithZero.exp_lt_one_iff]
    exact neg_one_lt_zero
  exact ⟨_,inferInstance,R.valuation_surjective.countable,v,R.valuation_surjective,
    closed_values v,hp,r.hom_surjective.countable,r.algClosed,r.charP hp⟩

end AWC.Valued
