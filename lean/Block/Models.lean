module

public import Block.Formula

/-! # Simultaneous weighted counts for all subgroups -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open scoped MonoidAlgebra
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable [Finite G] {R : Type u} [CommRing R] {w : R[G]}

theorem support_cut (hp : Supported p w) (H : Subgroup G) : Supported p (cut H w) := by
  intro x hx
  rw [cut_coeff]
  exact hp _ (by rw [← show H.subtype x = x.val from rfl,orderOf_injective _ H.subtype_injective]; exact hx)

structure Models (p n : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B))
    (w : R[G]) (u : Place K B → geometric K B U) : Prop where
  total : ∀ H : Subgroup G,
    tally (fun φ : {φ : geometric K B U →* H // Permitted p T φ} =>
      product (cut H w) T u φ.val) = moment n (cut H w)
  invariant : ∀ H : Subgroup G, InvariantValue p θ β T (product (cut H w) T u)

def Realized (p n : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B)) (w : R[G]) :=
  ∃ (U : Type) (_ : Field U) (_ : Algebra K U) (_ : Algebra B U) (_ : IsScalarTower K B U)
    (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U)
    (u : Place K B → geometric K B U), Extends τ θ ∧ Models p n θ β T w u

end AWC.Block.Marked
