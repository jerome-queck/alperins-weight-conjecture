-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CoverCount
public import AWC.PlaceCycles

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

/-! ## Ramification of the descended regular cover -/

variable [FiniteDimensional B E] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K R E]
    [CharZero R] [IsGalois E U] {T : Finset (Place K B)} {D : Finset (Place R E)}

theorem Enlarges.branches (d : Enlarges (forget B E U) M φ ψ)
    (hE : IsFunctionField R E) (ha : Onto p T φ)
    (hD : ∀ V : Place R E, V ∈ D ↔ V.restrict K B ∈ T) :
    Ell.Branches p (fixedField ψ.ker) D := by
  let Y := fixedField ψ.ker
  let _ : IsScalarTower R Y U := IsScalarTower.to₁₃₄ R E Y U
  have hU : IsFunctionField R U := hE.finite_extension
  have hh (W : Place R Y) :
      inertiaTest (p ∣ ·) (W.restrict R E ∈ D) (Place.ramificationIdx E W) := by
    obtain ⟨V,rfl⟩ := Place.restrict_surjective (k:=R) (F:=Y) hU W
    rw [d.ramification,Place.restrict_restrict,hD,Place.restrict_restrict]
    have ht := ha.2 (V.restrict K U)
    rw [Place.restrict_restrict] at ht
    exact ht
  exact ⟨fun W => (hh W).2,fun W => (hh W).1⟩

theorem descended [IsGalois B U] [FiniteDimensional K R]
    [FiniteDimensional K (algebraicClosure K U)] (hE : IsFunctionField R E)
    (hD : ∀ V : Place R E, V ∈ D ↔ V.restrict K B ∈ T)
    (hc : CoreFree p G) (ha : Onto p T φ)
    {h : Extends τ θ} {ht : Extends τ β} (hs : Chosen p M φ h ht)
    (a : Constants M K R) (hg : Generated B R E U)
    {ρ : E ≃+* E} (hr : Extends τ ρ) :
    Nat.card G * finrank B E ∣ M.index ∧
    ∃ (Y : Type) (_ : Field Y) (_ : Algebra R Y) (_ : Algebra E Y)
        (_ : IsScalarTower R E Y) (_ : FiniteDimensional E Y) (_ : IsGalois E Y) (η : Y ≃+* Y),
      finrank E Y = Nat.card G ∧ CoreFree p Gal(Y/E) ∧ IsIntegrallyClosedIn R Y ∧
      Ell.Branches p Y D ∧ Extends η ρ := by
  have hf := a.full hg
  obtain ⟨ψ,d⟩ := enlarge hf hs.stable ha.1 hc hs.p_group
  have ho := d.onto ha.1
  obtain ⟨η,hη⟩ := (d.preserves hs hr).motion
  refine ⟨?_,fixedField ψ.ker,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,η,quotient_degree ho,core_congr (quotientAut ho) hc,
    d.exact_constants a,d.branches hE ha hD,lower_motion hr hη⟩
  -- The descended surjection kills M. Its kernel has index |G| in the range.
  have hl : M ≤ (forget B E U).range := hf.symm ▸ le_sup_right
  have hk : M.comap (forget B E U) ≤ ψ.ker := fun g hm => d.kills g hm
  have hv := index_dvd_of_le hk
  rw [index_comap,index_ker,MonoidHom.range_eq_top.mpr ho,card_top] at hv
  rw [← index_forget (U:=U),← relIndex_mul_index hl]
  exact mul_dvd_mul_right hv _

end AWC.Arithmetic
