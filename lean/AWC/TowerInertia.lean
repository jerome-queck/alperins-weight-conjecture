module

public import AWC.CoverCount

/-! # Images of inertia in a tower of Galois extensions -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]

abbrev res (F E V : Type) [Field F] [Field E] [Field V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower F E V] [Normal F E] : Gal(V/F) →* Gal(E/F) :=
  AlgEquiv.restrictNormalHom E

omit [Algebra C F] [Algebra C E] [Algebra C V] [IsScalarTower C F E]
    [IsScalarTower C E V] [IsScalarTower C F V] in
theorem res_ker_iff [Normal F E] {g : Gal(V/F)} :
    res F E V g = 1 ↔ g ∈ (forget F E V).range := by
  rw [forget_range]
  constructor
  · intro h x
    exact (g.restrictNormal_commutes E x).symm.trans
      (congrArg (algebraMap E V) (DFunLike.congr_fun h x))
  intro h
  exact AlgEquiv.ext fun x => (algebraMap E V).injective ((g.restrictNormal_commutes E x).trans (h x))

variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]

omit [FiniteDimensional F E] [IsGalois E V] [IsGalois F V] [IsScalarTower C F E] in
theorem inertia_intersection (W : Place C V) :
    (res F E V).ker ⊓ inertia F W = (inertia E W).map (forget F E V) := by
  ext g
  rw [Subgroup.mem_inf,MonoidHom.mem_ker,res_ker_iff]
  constructor
  · rintro ⟨⟨h,rfl⟩,hh⟩
    have h' := inertia_iff.mp hh
    exact ⟨h,inertia_iff.mpr h',rfl⟩
  rintro ⟨h,hh,rfl⟩
  have h' := inertia_iff.mp hh
  exact ⟨⟨h,rfl⟩,inertia_iff.mpr h'⟩

variable [CharZero C]

theorem res_inertia (W : Place C V) :
    (inertia F W).map (res F E V) = inertia F (W.restrict C E) := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨g,hg,rfl⟩
    exact inertia_down (g.restrictNormal_commutes E) hg
  have hc := relIndex_mul_card (res F E V).ker (inertia F W)
  rw [relIndex_ker,inertia_intersection,card_map_of_injective forget_inj,
    inertia_card,inertia_card,Place.ramificationIdx_restrict_mul (F₀:=F) (F₁:=E) (k₁:=C),
    mul_comm (Place.ramificationIdx E W)] at hc
  rw [inertia_card]
  exact (Nat.eq_of_mul_eq_mul_right (Place.ramificationIdx_pos _ _) hc).ge

end AWC.Arithmetic
