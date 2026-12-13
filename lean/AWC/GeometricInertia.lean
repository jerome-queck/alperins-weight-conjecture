module

public import AWC.QuotientField
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-! # A valuation description of geometric inertia -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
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
