module

public import AWC.SieveCovers
public import AWC.SheetBounds

/-! # Inertia as point stabilizers over algebraically closed constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsAlgClosed C]
variable {G : Type*} [Group G] {p : ℕ}

theorem inertia_stab (hv : IsFunctionField C V) (W : Place C V) :
    inertia F W = MulAction.stabilizer Gal(V/F) W := by
  ext g
  rw [inertia_iff,← decomposition_iff,← Place.stabilizer_eq_decompositionSubgroup,
    MulAction.mem_stabilizer_iff]
  refine and_iff_left_of_imp fun hg x hx => ?_
  exact Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one g W hg
    (W.degree_eq_one_of_isAlgClosed_of_isFunctionField hv) (W.mem_integers_iff.mpr hx)

theorem inertia_smul (hv : IsFunctionField C V) (g : Gal(V/F)) (W : Place C V) :
    inertia F (g • W) = (inertia F W).map (MulAut.conj g).toMonoidHom := by
  rw [inertia_stab hv,inertia_stab hv]
  ext x
  obtain ⟨y,rfl⟩ := (MulAut.conj g).surjective x
  change _ ↔ (MulAut.conj g).toMonoidHom y ∈ _
  rw [Subgroup.mem_map_iff_mem (show Injective (MulAut.conj g).toMonoidHom from (MulAut.conj g).injective),MulAction.mem_stabilizer_iff,
    MulAction.mem_stabilizer_iff]
  rw [MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul]
  exact (MulAction.injective g).eq_iff

theorem inertia_image [IsGalois F V] (hv : IsFunctionField C V) {W W' : Place C V}
    (h : W.restrict C F = W'.restrict C F) (φ : Gal(V/F) →* G) :
    Nat.card ((inertia F W).map φ) = Nat.card ((inertia F W').map φ) := by
  obtain ⟨g,rfl⟩ := Place.exists_smul_eq_of_restrict_eq h
  rw [inertia_smul hv,Subgroup.map_map,
    show φ.comp (MulAut.conj g).toMonoidHom = (MulAut.conj (φ g)).toMonoidHom.comp φ by
      ext; simp [MulAut.conj_apply],
    ← Subgroup.map_map,card_map_of_injective (show Injective (MulAut.conj (φ g)).toMonoidHom from (MulAut.conj (φ g)).injective)]

def allowedAt (p : ℕ) (D : Finset (Place C F)) (φ : Gal(V/F) →* G) (W : Place C V) :=
  ramifies p (W.restrict C F ∈ D) (Nat.card ((inertia F W).map φ))

theorem allowedAt_congr [IsGalois F V] (hv : IsFunctionField C V) {W W' : Place C V}
    (h : W.restrict C F = W'.restrict C F) {D : Finset (Place C F)} {φ : Gal(V/F) →* G} :
    allowedAt p D φ W ↔ allowedAt p D φ W' := by
  rw [allowedAt,allowedAt,h,inertia_image hv h]

theorem mapped_zpowers {J : Type*} [Group J] (φ : J →* G) (x : J) :
    (zpowers x).map φ = zpowers (φ x) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(map_zpow φ x n).symm⟩
  exact zpowers_le.mpr ⟨x,mem_zpowers x,rfl⟩

omit [IsAlgClosed C] in
theorem allowedAt_cyclic [Fact p.Prime] {W : Place C V} {D : Finset (Place C F)}
    {φ : Gal(V/F) →* G} {x : Gal(V/F)} (h : inertia F W = zpowers x) :
    allowedAt p D φ W ↔ good p (W.restrict C F ∈ D) (φ x) := by
  rw [allowedAt,h,mapped_zpowers,Nat.card_zpowers,good_iff_order,ramifies]

end AWC.Arithmetic
