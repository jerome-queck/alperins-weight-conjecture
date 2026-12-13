module

public import AWC.RigidCount
public import AWC.RigidFamily
public import AWC.Divisibility

/-! # Reduction of the weight conjecture to comparison on a marked elliptic curve -/

@[expose] public section
noncomputable section
namespace AWC
open Ell Arithmetic WeierstrassCurve Curve TauCeti Cardinal
open scoped WeierstrassCurve
universe u

/-- Realize the number of generating tuples on a finite Galois extension.
The automorphism on the extension need not have the same order as its restriction. -/
def CountRealized {K B : Type} [Field K] [Field B] [Algebra K B]
    (p : ℕ) (G : Type*) [Group G] (T : Finset (Place K B)) (θ : B ≃+* B) (m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Field U) (_ : Algebra K U) (_ : Algebra B U) (_ : IsScalarTower K B U)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U),
    Extends τ θ ∧ Nat.card (Presentations p T U G) = m

def CoverComparison : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] (K : Type) [Field K]
    [CharZero K] [DecidableEq K] (A : WeierstrassCurve K) [A.IsElliptic]
    (Q : Fin n → A.toAffine.Point) (θ : A.toAffine.FunctionField ≃+* A.toAffine.FunctionField),
    #K = 𝔠 → 0 < n → Function.Injective Q → (∀ i, Q i ≠ 0) → IsOfFinOrder θ →
    CountRealized p G (labels (fun i => place (Q i))) θ (generatingCount p n G)

theorem alperin_of_comparison (h : CoverComparison.{u}) : AlperinWeight.{u} := by
  apply alperin_iff_counting.mpr
  intro p hp G _ _ hc _ b
  let _ := Classical.decEq Numbers
  obtain ⟨s,hs,K,_,_,_,A,_,P,β,X,_,hk,a⟩ := rigid_family p b (Nat.card G) b
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,a.positive,a.period⟩)
    a.positive a.order
  obtain ⟨U,_,_,_,_,_,_,τ,hτ,he⟩ := h p (p^s) G K (A⁄K)
    (fun i => mark P β X i.val) (shift β P) hk a.positive a.distinct a.affine hf
  exact ⟨s,hs,he ▸ a.divides hc hτ⟩

end AWC
