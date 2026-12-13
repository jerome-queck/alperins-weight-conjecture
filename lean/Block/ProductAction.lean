module

public import Block.ReadAt

/-! # Invariance of the product over all marked points -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable {R : Type u} [CommRing R] {w : MonoidAlgebra R G}
    {u : Place K B → geometric K B U} {φ : geometric K B U →* G}

def product (w : MonoidAlgebra R G) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) (φ : geometric K B U →* G) : R :=
  ∏ P ∈ T, w.coeff (φ (u P))

def Consistent (m : ℕ) (z : K) (c : ℤ) (T : Finset (Place K B))
    (w : MonoidAlgebra R G) (φ : geometric K B U →* G) :=
  ∀ P ∈ T, ∀ f g, Based m z c P f → Based m z c P g → w.coeff (φ f) = w.coeff (φ g)

def InvariantValue (p : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B))
    (v : (geometric K B U →* G) → R) : Prop :=
  ∀ y : R, Stable θ β (fun φ => Onto p T φ ∧ v φ = y)

variable [CharZero K] [IsGalois B U]

theorem invariant_product (hu : Frame m z c T u) (hs : Extends θ β)
    (ht : ∀ i : ℕ, ∀ P : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ T ↔ P ∈ T)
    (hz : ∀ i : ℕ, (β^i) z = z)
    (hc : ∀ φ : geometric K B U →* G, Permitted p T φ → Consistent m z c T w φ) :
    InvariantValue p θ β T (product w T u) := by
  rintro y i η h h' φ ⟨⟨ho,ha⟩,rfl⟩
  refine ⟨⟨ho.comp (geomConj h h').surjective,permitted_move (hs.pow i) (ht i) h ha⟩,?_⟩
  let e := Place.equivOfRingEquiv _ _ (hs.pow i)
  apply Finset.prod_bij (fun P _ => e P)
  · exact fun P hp => (ht i P).mpr hp
  · exact fun _ _ _ _ he => e.injective he
  · intro P hp
    exact ⟨e.symm P,(ht i _).mp (by change e (e.symm P) ∈ T; rwa [e.apply_symm_apply]),
      e.apply_symm_apply P⟩
  intro P hp
  have he : e P ∈ T := (ht i _).mpr hp
  exact hc φ ha _ he _ _ ((hu P hp).move h (hs.pow i) (hz i)) (hu _ he)

end AWC.Block.Marked
