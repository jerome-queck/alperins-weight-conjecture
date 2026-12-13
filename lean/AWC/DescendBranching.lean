module

public import AWC.ConstantInertia
public import AWC.EllipticObstruction

/-! # Ramification of the descended regular cover -/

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
variable [FiniteDimensional B E] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K R E]
    [CharZero R] [IsGalois E U] {T : Finset (Place K B)} {D : Finset (Place R E)}

theorem Enlarges.branches (d : Enlarges (forget B E U) M φ ψ)
    (hE : IsFunctionField R E) (ha : Admissible p T φ)
    (hD : ∀ V : Place R E, V ∈ D ↔ V.restrict K B ∈ T) :
    Ell.Branches p (fixedField ψ.ker) D := by
  let Y := fixedField ψ.ker
  let _ : IsScalarTower R Y U := IsScalarTower.to₁₃₄ R E Y U
  have hU : IsFunctionField R U := hE.finite_extension
  have hh (W : Place R Y) :
      ramifies p (W.restrict R E ∈ D) (Place.ramificationIdx E W) := by
    obtain ⟨V,rfl⟩ := Place.restrict_surjective (k:=R) (F:=Y) hU W
    rw [d.ramification,Place.restrict_restrict,hD,Place.restrict_restrict]
    have ht := ha.2 (V.restrict K U)
    rw [Place.restrict_restrict] at ht
    exact ht
  refine ⟨fun W h => (hh W).2 h,fun W h => ?_⟩
  obtain ⟨a,he⟩ := (hh W).1 h
  rw [he,pow_succ]
  exact dvd_mul_left _ _

theorem descended [IsGalois B U] [FiniteDimensional K R]
    [FiniteDimensional K (algebraicClosure K U)] (hE : IsFunctionField R E)
    (hD : ∀ V : Place R E, V ∈ D ↔ V.restrict K B ∈ T)
    (hc : CoreFree p G) (ha : Admissible p T φ)
    {h : Extends τ θ} {ht : Extends τ β} (hs : Chosen p M φ h ht)
    (a : Constants M K R) (hg : Generated B R E U)
    {ρ : E ≃+* E} (hr : Extends τ ρ) :
    finrank B E ∣ M.index ∧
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
  rw [← index_forget (U:=U),hf]
  exact index_dvd_of_le le_sup_right

end AWC.Arithmetic
