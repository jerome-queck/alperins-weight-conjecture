module

public import AWC.DescentConstants

/-! # Restricting a semilinear symmetry to fixed fields and constants -/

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

theorem restrict_motion (R : Type) [Field R] [Algebra R U] (η : U ≃+* U)
    (h : ∀ x, x ∈ Set.range (algebraMap R U) ↔ η x ∈ Set.range (algebraMap R U)) :
    ∃ ρ : R ≃+* R, Extends η ρ := by
  choose f hf using (fun c => (h (algebraMap R U c)).mp ⟨c,rfl⟩)
  have hi := (algebraMap R U).injective
  let g : R →+* R :=
    { toFun := f
      map_one' := hi (by rw [hf,map_one,map_one])
      map_zero' := hi (by rw [hf,map_zero,map_zero])
      map_add' a b := hi (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_mul' a b := hi (by rw [hf,map_mul,map_mul,map_mul,hf,hf]) }
  have hs : Surjective g := by
    intro d
    obtain ⟨a,ha⟩ := (h (η.symm (algebraMap R U d))).mpr (by rw [η.apply_symm_apply];exact ⟨d,rfl⟩)
    exact ⟨a,hi (show algebraMap R U (f a) = _ by rw [hf,ha,η.apply_symm_apply])⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,fun c => (hf c).symm⟩

def Preserves (h : Extends τ θ) (M : Subgroup Gal(U/B)) :=
  ∀ f, f ∈ M ↔ overConj h f ∈ M

theorem Preserves.fixed {h : Extends τ θ} (hm : Preserves h M) (x : U) :
    (∀ g ∈ M, g x = x) ↔ ∀ g ∈ M, g (τ x) = τ x := by
  constructor
  · intro hx g hg
    have he := hx (overConj h.symm g) ((hm _).mpr (by rwa [overConj_symm']))
    rw [overConj_apply,RingEquiv.symm_symm] at he
    exact (τ.symm_apply_eq.mp he)
  intro hx g hg
  have he := hx _ ((hm _).mp hg)
  rw [overConj_apply,τ.symm_apply_apply] at he
  exact τ.injective he

theorem Preserves.motion {h : Extends τ θ} (hm : Preserves h M) :
    ∃ ρ : fixedField M ≃+* fixedField M, Extends τ ρ := by
  apply restrict_motion
  intro x
  have he (z : U) : z ∈ Set.range (algebraMap (fixedField M) U) ↔ ∀ g ∈ M, g z = z :=
    (show z ∈ Set.range (algebraMap (fixedField M) U) ↔ z ∈ fixedField M from
      ⟨by rintro ⟨c,rfl⟩;exact c.property,fun hz => ⟨⟨_,hz⟩,rfl⟩⟩).trans (mem_fixedField_iff _ _)
  rw [he,he,hm.fixed]

theorem lower_motion {ρ : R ≃+* R} (ht : Extends τ β) (hr : Extends τ ρ) :
    Extends ρ β := by
  intro c
  apply (algebraMap R U).injective
  rw [← hr,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,ht]

omit [Algebra K B] [IsScalarTower K B U] in
theorem Constants.motion (a : Constants M K R) {h : Extends τ θ}
    (hm : Preserves h M) (ht : Extends τ β) :
    ∃ ρ : R ≃+* R, Extends τ ρ ∧ Extends ρ β := by
  have he (x : U) : x ∈ Set.range (algebraMap R U) ↔ τ x ∈ Set.range (algebraMap R U) := by
    rw [a,a,hm.fixed]
    refine and_congr ⟨algebraic_motion ht,fun hx => ?_⟩ Iff.rfl
    simpa using algebraic_motion ht.symm hx
  obtain ⟨ρ,hr⟩ := restrict_motion R τ he
  exact ⟨ρ,hr,lower_motion ht hr⟩

end AWC.Arithmetic
