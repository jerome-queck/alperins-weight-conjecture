module

public import AWC.MarkedQuotients

/-! # The inertia images before and after descending the constants agree -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]
variable {E : Type} [Field E] [Algebra B E] [Algebra E U] [IsScalarTower B E U]
    [Algebra R E] [IsScalarTower R E U]
    {φ : geometric K B U →* G} {ψ : Gal(U/E) →* G}
open TauCeti
variable [FiniteDimensional B U] [FiniteDimensional E U]

theorem valuation_constants (K : Type) [Field K] [Algebra K R] [Algebra K U]
    [IsScalarTower K R U] (V : Place R U) :
    (V.restrict K U).valuation = V.valuation := by
  symm
  apply Valuation.eq_of_isEquiv_of_surjective V.valuation_surjective
    (V.restrict K U).valuation_surjective
  have h := (Place.restrict_eq_iff_isEquiv_comap K U V (V.restrict K U)).mp rfl
  rwa [Algebra.algebraMap_self,Valuation.comap_id] at h

theorem forget_inertia (V : Place R U) (g : Gal(U/E)) :
    forget B E U g ∈ inertia B (V.restrict K U) ↔ g ∈ inertia E V := by
  rw [inertia_iff,inertia_iff,valuation_constants]
  rfl

theorem Enlarges.same_image (d : Enlarges (forget B E U) M φ ψ) (V : Place R U) :
    (inertia E V).map ψ = (localGroup B (V.restrict K U)).map φ := by
  ext y
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hh := (forget_inertia (B:=B) (K:=K) V g).mpr hg
    exact ⟨⟨_,inertia_geometric _ hh⟩,hh,(d.on_normal g _ rfl).symm⟩
  rintro ⟨f,hf,rfl⟩
  have he : f.val ∈ (forget B E U).range := by
    rw [d.full]; exact (le_sup_left : geometric K B U ≤ geometric K B U ⊔ M) f.property
  obtain ⟨g,hg⟩ := he
  refine ⟨g,(forget_inertia (B:=B) (K:=K) V g).mp ?_,d.on_normal g f hg⟩
  rw [hg]
  exact hf

theorem Enlarges.ramification [CharZero R] [IsGalois E U]
    (d : Enlarges (forget B E U) M φ ψ) (V : Place R U) :
    Place.ramificationIdx E (V.restrict R (fixedField ψ.ker)) =
      Nat.card ((localGroup B (V.restrict K U)).map φ) := by
  rw [inertia_quotient V ψ,d.same_image V]

end AWC.Arithmetic
