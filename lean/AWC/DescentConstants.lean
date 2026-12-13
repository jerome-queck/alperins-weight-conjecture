module

public import AWC.SymmetrySelection

/-! # The constant field of a fixed subextension -/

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

def Constants (M : Subgroup Gal(U/B)) (K R : Type) [Field K] [Field R]
    [Algebra K U] [Algebra R U] : Prop :=
  ∀ x : U, x ∈ Set.range (algebraMap R U) ↔ IsAlgebraic K x ∧ ∀ g ∈ M, g x = x

theorem constants_exist (K : Type) [Field K] [Algebra K B] [Algebra K U]
    [IsScalarTower K B U] [FiniteDimensional K (algebraicClosure K U)]
    (M : Subgroup Gal(U/B)) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (_ : Algebra R U)
      (_ : IsScalarTower K R U), FiniteDimensional K R ∧ Constants M K R := by
  let R := algebraicClosure K U ⊓ (fixedField M).restrictScalars K
  have hl : R ≤ algebraicClosure K U := inf_le_left
  have hf : FiniteDimensional K R :=
    FiniteDimensional.of_injective (inclusion hl).toLinearMap (inclusion hl).injective
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,hf,fun x => ?_⟩
  have hh : x ∈ Set.range (algebraMap R U) ↔ x ∈ R :=
    ⟨by rintro ⟨z,rfl⟩;exact z.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  rw [hh,show x ∈ R ↔ x ∈ algebraicClosure K U ∧ x ∈ fixedField M from Iff.rfl,
    mem_algebraicClosure_iff,mem_fixedField_iff]

def onConstants (K : Type) [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    (g : Gal(U/B)) : Gal((algebraicClosure K U)/K) where
  toFun x := ⟨g x.val,mem_algebraicClosure_iff.mpr
    (algebraic_motion (τ:=g.toRingEquiv) (β:=RingEquiv.refl K)
      (g.restrictScalars K).commutes (mem_algebraicClosure_iff.mp x.property))⟩
  invFun x := ⟨g.symm x.val,mem_algebraicClosure_iff.mpr
    (algebraic_motion (τ:=g.symm.toRingEquiv) (β:=RingEquiv.refl K)
      (g.symm.restrictScalars K).commutes (mem_algebraicClosure_iff.mp x.property))⟩
  left_inv _ := Subtype.ext (g.symm_apply_apply _)
  right_inv _ := Subtype.ext (g.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  commutes' c := Subtype.ext ((g.restrictScalars K).commutes c)

def resHom (K B U : Type) [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] :
    Gal(U/B) →* Gal((algebraicClosure K U)/K) :=
  ⟨⟨onConstants K,rfl⟩,fun _ _ => rfl⟩

theorem res_ker : (resHom K B U).ker = geometric K B U := by
  ext g
  rw [MonoidHom.mem_ker,geom_iff]
  refine ⟨fun h x hx => ?_,fun h => AlgEquiv.ext fun x => Subtype.ext
    (h x.val (mem_algebraicClosure_iff.mp x.property))⟩
  exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x,mem_algebraicClosure_iff.mpr hx⟩ :
    algebraicClosure K U))

omit [Algebra K R] [IsScalarTower K R U] in
theorem Constants.fixed_iff [FiniteDimensional K (algebraicClosure K U)] (a : Constants M K R)
    (g : Gal(U/B)) :
    (∀ r : R, g (algebraMap R U r) = algebraMap R U r) ↔ g ∈ geometric K B U ⊔ M := by
  constructor
  · intro h
    have he : resHom K B U g ∈ M.map (resHom K B U) := by
      rw [← fixingSubgroup_fixedField (M.map _),IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hm : x.val ∈ Set.range (algebraMap R U) := by
        refine (a _).mpr ⟨mem_algebraicClosure_iff.mp x.property,fun f hf => ?_⟩
        exact congrArg Subtype.val ((mem_fixedField_iff _ _).mp hx (resHom K B U f) ⟨f,hf,rfl⟩)
      obtain ⟨r,hr⟩ := hm
      exact Subtype.ext (show g x.val = x.val by rw [← hr,h])
    obtain ⟨m,hm,hg⟩ := he
    have hn : g*m⁻¹ ∈ geometric K B U := by
      rw [← res_ker,MonoidHom.mem_ker,map_mul,map_inv,hg,mul_inv_cancel]
    exact mem_sup_of_normal_left.mpr ⟨_,hn,m,hm,inv_mul_cancel_right _ _⟩
  intro h r
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_left.mp h
  have hr := (a (algebraMap R U r)).mp ⟨r,rfl⟩
  rw [AlgEquiv.mul_apply,hr.2 _ hy,geom_iff.mp hx _ hr.1]

end AWC.Arithmetic
