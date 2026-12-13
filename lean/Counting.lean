import AWC.Theorem

/-! # Generating tuples for a punctured torus

Theorem 1.1 of the companion. The proof starts with the sphere comparison
and the rigid family, before the reduction to Alperin's weight formula.
-/

namespace AWC
open Ell Arithmetic WeierstrassCurve Curve TauCeti Cardinal
open scoped WeierstrassCurve

universe u

theorem cover_comparison : CoverComparison.{u} :=
  comparison_of_complex (complex_of_sphere Sphere.systems sphere_existence)

theorem generating_tuple_divisibility (p : ℕ) [Fact p.Prime] (G : Type u)
    [Group G] [Finite G] (hc : CoreFree p G) (b s : ℕ) :
    ∃ e ≥ s, p^b ∣ generatingCount p (p^e) G := by
  let _ := Classical.decEq Numbers
  obtain ⟨e,he,K,_,_,_,A,_,P,β,X,_,hk,a⟩ := rigid_family p b (Nat.card G) s
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,a.positive,a.period⟩)
    a.positive a.order
  obtain ⟨U,_,_,_,_,_,_,τ,hτ,heq⟩ := cover_comparison p (p^e) G K (A⁄K)
    (fun i => mark P β X i.val) (shift β P) hk a.positive a.distinct a.affine hf
  exact ⟨e,he,heq ▸ a.divides hc hτ⟩

end AWC

#print axioms AWC.cover_comparison
#print axioms AWC.generating_tuple_divisibility
