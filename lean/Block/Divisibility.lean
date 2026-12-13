module

public import Block.Elliptic
public import Block.Divisor
public import Block.ImageMass
public import Block.Family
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
theorem criterion : Criterion.{u} := by
  intro p hp G _ _ _ R _ _ _ w hw hs b j
  let _ := Classical.decEq Numbers
  obtain ⟨s,hs',K,_,_,_,A,_,P,β,X,_,hk,h⟩ := simultaneous p b (Nat.card G) j
  have a := h _ le_rfl
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,a.positive,a.period⟩)
    a.positive a.order
  obtain ⟨z,hz,hz'⟩ := fixed_root β (Nat.card G) Nat.card_pos.ne'
  obtain ⟨U,_,_,_,_,_,_,τ,u,hτ,hu⟩ :=
    elliptic hk (fun i : Fin (p^s) => Ell.mark P β X i.val) a.distinct hf (shift_over β P)
      a.stable hz hz' hw hs
  refine ⟨s,hs',imageMass p w (branchSet P β X (p^s)) u,hu.sum,fun H hc => ?_⟩
  rw [image_onto]
  exact divides (h _ (Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card)) hc hτ _ (hu.invariant H)

end AWC.Block.Marked
