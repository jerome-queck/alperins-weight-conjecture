-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Realization
public import Block.Divisor
public import Block.Images
public import Block.TupleOrbits
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The weighted image divisibility theorem -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open WeierstrassCurve AWC.Ell
open scoped WeierstrassCurve

theorem fixed_root {F K : Type} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed F] [CharZero F] (β : Gal(K/F)) (m : ℕ) (hm : m ≠ 0) :
    ∃ z : K, orderOf z = m ∧ ∀ i : ℕ, (β.toRingEquiv^i) z = z := by
  let _ : NeZero (m : F) := ⟨Nat.cast_ne_zero.mpr hm⟩
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  refine ⟨algebraMap F K w,(hw.map_of_injective (algebraMap F K).injective).eq_orderOf.symm,
    fun i => ?_⟩
  rw [ring_pow]
  exact (β^i).commutes _

set_option maxHeartbeats 1000000 in
theorem decompose_at (p : ℕ) [Fact p.Prime] (G R : Type u)
    [Group G] [Finite G] [Fintype (Subgroup G)] [CommRing R] [IsDomain R] [CharZero R]
    (w : MonoidAlgebra R G) (hw : Central w) (hs : Supported p w) (b s : ℕ)
    (hr : threshold p b (Nat.card G) ≤ s) (H : Subgroup G) (hc : CoreFree p H) :
    (p : R)^((Nat.card H).factorization p + b) ∣ Tuples.total (p^s) w H := by
  let _ := Classical.decEq Numbers
  obtain ⟨K,_,_,_,A,_,P,β,X,_,hk,h⟩ := rigid_family_at p s (lt_of_lt_of_le (Nat.zero_lt_succ _) hr)
  have a := h b _ hr
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,a.positive,a.period⟩)
    a.positive a.order
  obtain ⟨z,hz,hz'⟩ := fixed_root β (Nat.card G) Nat.card_pos.ne'
  obtain ⟨U,_,_,_,_,_,_,τ,u,hτ,hu⟩ :=
    elliptic hk (fun i : Fin (p^s) => Ell.mark P β X i.val) a.distinct hf (shift_over β P)
      a.stable hz hz' hw hs
  rw [Tuples.exact_image hu.sum, image_onto]
  have hH := (threshold_dvd Nat.card_pos H.card_subgroup_dvd_card).trans hr
  exact divides (h b _ hH) hc hτ _ (hu.invariant H)

end AWC.Block.Marked

namespace AWC.Block.Tuples
open MonoidAlgebra
open scoped Classical MonoidAlgebra

theorem polynomial_dvd (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] (b s : ℕ)
    (hs : Ell.threshold p b (Nat.card G) ≤ s) (J : Subgroup G) (hJ : CoreFree p J) :
    (p : Polys G)^((Nat.card J).factorization p + b) ∣ total (p^s) (classVariables p G) J := by
  let _ := Fintype.ofFinite (Subgroup G)
  have hd : Central (classVariables p G) := by
    apply central_of_coeff
    intro x y h
    simp only [classVariables,coeff_fromCoeffs,h,order_congr h]
  have hz : Supported p (classVariables p G) := by
    intro x hx
    simp [classVariables,hx]
  exact Marked.decompose_at p G (Polys G) _ hd hz b s hs J hJ

end AWC.Block.Tuples

namespace AWC
open Block Block.Tuples MulAction Subgroup
open scoped MonoidAlgebra Classical
universe u

/-- One exponent bound works for every coefficient ring and every
subgroup with trivial p-core. Descent supplies the p-part of the image order as well. -/
theorem weighted_generating_tuple_divisibility (p : ℕ) [Fact p.Prime] (G R : Type*)
    [Group G] [Finite G] [CommRing R] (d : R[G]) (hc : Central d) (hs : Supported p d) (b s : ℕ)
    (hr : Ell.threshold p b (Nat.card G) ≤ s) :
    ∀ J : Subgroup G, CoreFree p J → (p : R)^((Nat.card J).factorization p + b) ∣ total (p^s) d J := by
  exact fun J hJ => eval_dvd hc hs J (polynomial_dvd p G b s hr J hJ)

namespace Block.Marked

theorem criterion : Criterion.{u} := by
  intro p hp G _ _ _ R _ _ _ d hc hs b j
  let s := max j (Ell.threshold p b (Nat.card G))
  refine ⟨s, le_max_left _ _, total (p^s) d, partition (p^s) d, fun J hJ => ?_⟩
  exact (pow_dvd_pow _ (Nat.le_add_left _ _)).trans
    (weighted_generating_tuple_divisibility p G R d hc hs b s (le_max_right _ _) J hJ)

end Block.Marked

/-- Uniform divisibility modulo simultaneous conjugation. The threshold works
for every multiset, including those for which no tuple exists. -/
theorem uniform_tuple_divisibility_at (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [Finite G] (hc : pCore p G = ⊥) (b s : ℕ)
    (hs : Ell.threshold p b (Nat.card G) ≤ s)
    (M : Multiset (ConjClasses G)) :
    p^b ∣ Nat.card (orbitRel.Quotient G (Prescribed p (p^s) M)) := by
  have h := polynomial_dvd p G b s hs ⊤ (pCore_eq_bot_iff.mp hc).top
  rw [card_top] at h
  obtain ⟨f,hf⟩ := h
  apply Ell.cancel_factor (a := Nat.card G) Nat.card_pos.ne'
  -- Multiplying by |Z(G)| lets us cancel |G| directly.
  conv_rhs => rw [← (center G).card_mul_index, Nat.mul_assoc, ← card_orbits]
  apply dvd_mul_of_dvd_right
  rw [← Int.natCast_dvd_natCast,← coeff_total,hf,← Nat.cast_pow,
    ← MvPolynomial.C_eq_natCast,MvPolynomial.coeff_C_mul]
  exact dvd_mul_right _ _

/-- The quantifier order of Theorem 3.1 in the September preprint. -/
theorem uniform_tuple_divisibility (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [Finite G] (hc : pCore p G = ⊥) (b : ℕ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ M : Multiset (ConjClasses G),
      p^b ∣ Nat.card (orbitRel.Quotient G (Prescribed p (p^s) M)) :=
  ⟨_, uniform_tuple_divisibility_at p G hc b⟩

end AWC
