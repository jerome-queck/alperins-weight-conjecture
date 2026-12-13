module

public import AWC.TowerInertia
public import AWC.Generate

/-! # All homomorphisms with the prescribed inertia and their surjective part -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {p n : ℕ} {G : Type*} [Group G]

theorem finite_homs (H G : Type*) [Group H] [Group G] [Finite H] [Finite G] :
    Finite (H →* G) :=
  Finite.of_injective (fun f : H →* G => (f : H → G)) DFunLike.coe_injective

section
variable [FiniteDimensional F V] {T : Finset (Place C F)}

def Accepts (p : ℕ) (T : Finset (Place C F)) (φ : Gal(V/F) →* G) : Prop :=
  ∀ W : Place C V,
    ramifies p (W.restrict C F ∈ T) (Nat.card ((inertia F W).map φ))

abbrev Maps (p : ℕ) (T : Finset (Place C F)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra F V] [IsScalarTower C F V] [FiniteDimensional F V] [Group G] :=
  {φ : Gal(V/F) →* G // Accepts p T φ}

theorem accepts_inclusion (H : Subgroup G) (φ : Gal(V/F) →* H) :
    Accepts p T (H.subtype.comp φ) ↔ Accepts p T φ := by
  simp only [Accepts,← Subgroup.map_map,Subgroup.card_map_of_injective H.subtype_injective]

theorem sieve_covers (p : ℕ) (T : Finset (Place C F)) (V : Type) (G : Type*)
    [Group G] [Finite G] [Field V] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] :
    sieve (fun H : Subgroup G => (Nat.card (Maps p T V H) : ℤ)) = Nat.card (Covers p T V G) := by
  let _ := finite_homs Gal(V/F) G
  have hh (H : Subgroup G) :
      (Nat.card (Maps p T V H) : ℤ) =
      Nat.card {φ : Gal(V/F) →* G // Accepts p T φ ∧ φ.range ≤ H} := by
    let _ := finite_homs Gal(V/F) H
    apply restrict_count _ _ _ _ (fun f => H.subtype.comp f)
    · intro f g e
      exact MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
    · intro f
      constructor
      · rintro ⟨g,rfl⟩ y ⟨x,rfl⟩
        exact (g x).property
      intro h
      exact ⟨f.codRestrict H (fun x => h ⟨x,rfl⟩),rfl⟩
    exact accepts_inclusion _
  rw [funext hh,sieve_count (Accepts p T) MonoidHom.range]
  apply congrArg
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun f => by
    simp only [Qualifies,Accepts,Equiv.refl_apply,MonoidHom.range_eq_top,and_comm]))

end

variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]

theorem maps_mono [CharZero C] [Finite G] (p : ℕ) (T : Finset (Place C F)) :
    Nat.card (Maps p T E G) ≤ Nat.card (Maps p T V G) := by
  let _ := finite_homs Gal(V/F) G
  let i : Maps p T E G → Maps p T V G := fun φ => ⟨φ.val.comp (res F E V),fun W => by
    rw [← Subgroup.map_map,res_inertia]
    have h := φ.property (W.restrict C E)
    rw [Place.restrict_restrict] at h
    exact h⟩
  apply Nat.card_le_card_of_injective i
  intro φ ψ h
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  obtain ⟨f,rfl⟩ := AlgEquiv.restrictNormalHom_surjective V g
  exact DFunLike.congr_fun (congrArg Subtype.val h) f

end AWC.Arithmetic
