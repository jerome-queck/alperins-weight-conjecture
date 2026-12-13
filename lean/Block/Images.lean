module

public import Block.Models

/-! # Partition by the exact image of a homomorphism -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {X Y : Type*} {R : Type*} [Finite X] [Fintype Y] [PartialOrder Y] [CommRing R]

theorem sum_images (P : X → Prop) (im : X → Y) (v : X → R) (H : Y) :
    tally (fun x : {x // P x ∧ im x ≤ H} => v x.val) =
      ∑ J, if J ≤ H then tally (fun x : {x // P x ∧ im x = J} => v x.val) else 0 := by
  let _ := Fintype.ofFinite X
  simp_rw [tally_subtype (f:=v),tally_sum]
  rw [← Finset.sum_filter,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x
  · simp only [h,true_and]
    rw [Finset.sum_ite_eq]
    simp
  simp [h]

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

end AWC.Block.Marked
