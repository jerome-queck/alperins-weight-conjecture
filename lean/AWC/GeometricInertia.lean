-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.ExtendedSymmetry
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-! # Geometric inertia on the quotient field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]

/-! ## Degree, group and exact constants of the quotient field -/

section
open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]
variable {E : Type} [Field E] [Algebra B E] [Algebra E U] [IsScalarTower B E U]
    [Algebra R E] [IsScalarTower R E U]
    {φ : geometric K B U →* G} {ψ : Gal(U/E) →* G}

theorem core_congr {H : Type*} [Group H] (e : H ≃* G) (h : CoreFree p G) :
    CoreFree p H := by
  intro P hn hp
  apply (P.map_eq_bot_iff_of_injective (f:=e.toMonoidHom) e.injective).mp
  exact h _ (hn.map e.toMonoidHom e.surjective) (hp.map _)

variable [FiniteDimensional E U] [IsGalois E U]

def quotientAut (ho : Surjective ψ) : Gal((fixedField ψ.ker)/E) ≃* G :=
  (IsGalois.normalAutEquivQuotient ψ.ker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ ho)

theorem quotient_degree (ho : Surjective ψ) :
    finrank E (fixedField ψ.ker) = Nat.card G := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (quotientAut ho).toEquiv

omit [FiniteDimensional E U] [IsGalois E U] [Algebra K B] [IsScalarTower K B U] in
theorem Enlarges.exact_constants [FiniteDimensional K R] (a : Constants M K R)
    (d : Enlarges (forget B E U) M φ ψ) : IsIntegrallyClosedIn R (fixedField ψ.ker) := by
  let _ : IsScalarTower R (fixedField ψ.ker) U := IsScalarTower.to₁₃₄ R E (fixedField ψ.ker) U
  refine ⟨(algebraMap R (fixedField ψ.ker)).injective,fun {x} => ⟨fun h => ?_,?_⟩⟩
  · have hx : IsIntegral R (x.val : U) :=
      h.map (IsScalarTower.toAlgHom R (fixedField ψ.ker) U)
    have ht : IsAlgebraic K (x.val : U) :=
      (isIntegral_trans (R:=K) _ hx).isAlgebraic
    have hm : ∀ g ∈ M, g x.val = x.val := by
      intro g hg
      have he : g ∈ (forget B E U).range := by
        rw [d.full]; exact (le_sup_right : M ≤ geometric K B U ⊔ M) hg
      obtain ⟨f,rfl⟩ := he
      exact (mem_fixedField_iff _ _).mp x.property f (d.kills f hg)
    obtain ⟨r,hr⟩ := (a _).mpr ⟨ht,hm⟩
    exact ⟨r,Subtype.ext (show algebraMap (fixedField ψ.ker) U (algebraMap R (fixedField ψ.ker) r) = x.val by
      rwa [← IsScalarTower.algebraMap_apply])⟩
  rintro ⟨r,rfl⟩
  exact isIntegral_algebraMap

end

/-! ## A valuation description of geometric inertia -/

open TauCeti Module
variable [FiniteDimensional B U] {V : Place K U}

abbrev inertia (B : Type) [Field B] [Algebra B U] (V : Place K U) : Subgroup Gal(U/B) :=
  (Place.inertiaField B V).fixingSubgroup

abbrev localGroup (B : Type) [Field B] [Algebra B U] (V : Place K U) :
    Subgroup (geometric K B U) := (inertia B V).subgroupOf (geometric K B U)

omit [FiniteDimensional B U] in
theorem decomposition_iff {g : Gal(U/B)} : g ∈ V.integers.decompositionSubgroup B ↔
    ∀ x, V.valuation (g x) = V.valuation x := by
  rw [← Place.stabilizer_eq_decompositionSubgroup,MulAction.mem_stabilizer_iff]
  constructor
  · intro h x
    rw [← h,Place.valuation_smul_apply,h]
  intro h
  ext x
  rw [Place.valuation_smul,← h (g.symm x),g.apply_symm_apply]

theorem inertia_iff {g : Gal(U/B)} : g ∈ inertia B V ↔
    (∀ x, V.valuation (g x) = V.valuation x) ∧
    ∀ x, V.valuation x ≤ 1 → V.valuation (g x - x) < 1 := by
  rw [inertia,Place.fixingSubgroup_inertiaField]
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨decomposition_iff.mp f.property,fun x hx => ?_⟩
    have h := (ValuationSubring.mem_inertiaSubgroup_iff _ _).mp hf
      ⟨x,V.mem_integers_iff.mpr hx⟩
    rw [← sub_eq_zero,← map_sub,V.residue_eq_zero_iff_valuation_lt_one] at h
    exact h
  rintro ⟨hd,h⟩
  refine ⟨⟨g,decomposition_iff.mpr hd⟩,?_,rfl⟩
  apply (ValuationSubring.mem_inertiaSubgroup_iff _ _).mpr
  intro x
  rw [← sub_eq_zero,← map_sub,V.residue_eq_zero_iff_valuation_lt_one]
  exact h _ (V.mem_integers_iff.mp x.property)

theorem inertia_geometric (V : Place K U) : inertia B V ≤ geometric K B U := by
  intro g hg x hx
  by_cases hn : x = 0
  · rw [hn,map_zero]
  have he := (inertia_iff.mp hg).2 x (V.valuation_eq_one_of_isAlgebraic hx hn).le
  by_contra hy
  have hv : IsAlgebraic K (g x) := algebraic_motion (τ:=g.toRingEquiv)
    (β:=RingEquiv.refl K) (g.restrictScalars K).commutes hx
  exact he.ne (V.valuation_eq_one_of_isAlgebraic (hv.sub hx) (sub_ne_zero.mpr hy))

theorem inertia_quotient [CharZero K] [IsGalois B U] (V : Place K U)
    (ψ : Gal(U/B) →* G) :
    Place.ramificationIdx B (Place.restrict K (IntermediateField.fixedField ψ.ker) V) =
      Nat.card ((inertia B V).map ψ) := by
  let _ : CharZero (V.restrict K B).ResidueField :=
    Algebra.charZero_of_charZero K _
  rw [Place.ramificationIdx_restrict_eq_relIndex,IntermediateField.fixingSubgroup_fixedField,
    relIndex_ker]

end AWC.Arithmetic
