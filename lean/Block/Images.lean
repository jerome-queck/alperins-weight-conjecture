-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Formula

/-! # Partition by the exact image of a homomorphism -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

section
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable {H : Subgroup G}

def restrictMaps (p : ℕ) (T : Finset (Place K B)) (U : Type) [Field U] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U] (H : Subgroup G) :
    {φ : geometric K B U →* H // Permitted p T φ} ≃
      {φ : geometric K B U →* G // Permitted p T φ ∧ φ.range ≤ H} where
  toFun φ := ⟨H.subtype.comp φ.val,(permitted_inclusion _ _).mpr φ.property,
    fun _ ⟨x,hx⟩ => hx ▸ (φ.val x).property⟩
  invFun φ := ⟨φ.val.codRestrict H (fun x => φ.property.2 ⟨x,rfl⟩),
    (permitted_inclusion _ _).mp φ.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ontoMaps (p : ℕ) (T : Finset (Place K B)) (U : Type) [Field U] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U] (H : Subgroup G) :
    {φ : geometric K B U →* H // Onto p T φ} ≃
      {φ : geometric K B U →* G // Permitted p T φ ∧ φ.range = H} where
  toFun φ := ⟨H.subtype.comp φ.val,(permitted_inclusion _ _).mpr φ.property.2,by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr φ.property.1,Subgroup.map_top,range_subtype]⟩
  invFun φ := ⟨φ.val.codRestrict H (fun x => φ.property.2.le (show φ.val x ∈ φ.val.range from ⟨x,rfl⟩)),by
    refine ⟨fun y => ?_,(permitted_inclusion _ _).mp φ.property.1⟩
    obtain ⟨x,hx⟩ := show y.val ∈ φ.val.range from φ.property.2.ge y.property
    exact ⟨x,Subtype.ext hx⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end

/-! ## The weighted contribution of a subgroup is its surjective count -/

open scoped MonoidAlgebra
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable [Finite G] {R : Type u} [CommRing R] {w : R[G]}
    {u : Place K B → geometric K B U}

omit [IsScalarTower K B U] [FiniteDimensional B U] [Finite G] in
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
  refine Eq.trans ?_ (tally_by_image (Permitted p T) MonoidHom.range (product w T u) H)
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
