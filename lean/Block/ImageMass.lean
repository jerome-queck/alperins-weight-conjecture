module

public import Block.Images

/-! # The weighted contribution of a subgroup is its surjective count -/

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
    {u : Place K B → geometric K B U}

omit [IsScalarTower K B U] [FiniteDimensional B U] in
theorem product_cut (w : R[G]) (H : Subgroup G) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) (φ : geometric K B U →* H) :
    product (cut H w) T u φ = product w T u (H.subtype.comp φ) := by
  apply Finset.prod_congr rfl
  exact fun _ _ => cut_coeff _ _ _

def imageMass (p : ℕ) (w : R[G]) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) (J : Subgroup G) : R :=
  let _ := finite_homs (geometric K B U) G
  tally (fun φ : {φ : geometric K B U →* G // Permitted p T φ ∧ φ.range = J} =>
    product w T u φ.val)

theorem Models.sum [Fintype (Subgroup G)] (h : Models p n θ β T w u) (H : Subgroup G) :
    moment n (cut H w) = ∑ J, if J ≤ H then imageMass p w T u J else 0 := by
  let _ := finite_homs (geometric K B U) G
  rw [← h.total H]
  refine Eq.trans ?_ (sum_images (Permitted p T) MonoidHom.range (product w T u) H)
  exact tally_equiv (restrictMaps p T U H) _ _ fun φ => product_cut w H T u φ.val

theorem image_onto (p : ℕ) (w : R[G]) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) (H : Subgroup G) :
    let _ := finite_homs (geometric K B U) H
    imageMass p w T u H =
      tally (fun φ : {φ : geometric K B U →* H // Onto p T φ} => product (cut H w) T u φ.val) := by
  let _ := finite_homs (geometric K B U) H
  let _ := finite_homs (geometric K B U) G
  exact (tally_equiv (ontoMaps p T U H) _ _ fun φ => product_cut w H T u φ.val).symm

end AWC.Block.Marked
