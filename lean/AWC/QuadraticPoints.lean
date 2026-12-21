-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SieveCovers
public import AWC.SheetBounds

/-! # Places and stabilizers on a quadratic cover -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side

/-! ## Inertia as point stabilizers over algebraically closed constants -/

section
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsAlgClosed C]
variable {G : Type*} [Group G] {P : ℕ → Prop}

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

def allowedAt (P : ℕ → Prop) (D : Finset (Place C F)) (φ : Gal(V/F) →* G) (W : Place C V) :=
  inertiaTest P (W.restrict C F ∈ D) (Nat.card ((inertia F W).map φ))

theorem allowedAt_congr [IsGalois F V] (hv : IsFunctionField C V) {W W' : Place C V}
    (h : W.restrict C F = W'.restrict C F) {D : Finset (Place C F)} {φ : Gal(V/F) →* G} :
    allowedAt P D φ W ↔ allowedAt P D φ W' := by
  rw [allowedAt,allowedAt,h,inertia_image hv h]

theorem mapped_zpowers {J : Type*} [Group J] (φ : J →* G) (x : J) :
    (zpowers x).map φ = zpowers (φ x) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,(map_zpow φ x n).symm⟩
  exact zpowers_le.mpr ⟨x,mem_zpowers x,rfl⟩

omit [IsAlgClosed C] in
theorem allowedAt_cyclic {W : Place C V} {D : Finset (Place C F)}
    {φ : Gal(V/F) →* G} {x : Gal(V/F)} (h : inertia F W = zpowers x) :
    allowedAt P D φ W ↔ allowed (fun y => P (orderOf y)) (W.restrict C F ∈ D) (φ x) := by
  rw [allowedAt,h,mapped_zpowers,Nat.card_zpowers]
  by_cases hw : W.restrict C F ∈ D <;> simp [inertiaTest, allowed, hw, orderOf_eq_one_iff]

end

/-! ## The two cosets and the cyclic groups at the two kinds of points -/

section
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {p : ℕ}
    {D : Finset (Place C E)}

section
omit [Algebra C F] [Algebra C E] [Algebra C V] [IsScalarTower C F E]
    [IsScalarTower C E V] [IsScalarTower C F V]

theorem two_exists [FiniteDimensional F E] [IsGalois F E] [Normal F V]
    (h : finrank F E = 2) : ∃ χ t, Two (forget F E V) χ t := by
  have hc := (IsGalois.card_aut_eq_finrank F E).trans h
  let e := mulEquivOfPrimeCardEq hc (show Nat.card Side = 2 by rw [Nat.card_eq_fintype_card];decide)
  obtain ⟨u,hu⟩ := e.surjective cross
  obtain ⟨t,rfl⟩ := AlgEquiv.restrictNormalHom_surjective V u
  refine ⟨e.toMonoidHom.comp (res F E V),t,forget_inj,fun g => ?_,hu⟩
  change e (res F E V g) = 1 ↔ g ∈ (forget F E V).range
  rw [← res_ker_iff]
  exact map_eq_one_iff e e.injective

theorem two_ker [Normal F E] (s : Two (forget F E V) χ t) :
    (res F E V).ker = χ.ker := by
  ext g
  rw [MonoidHom.mem_ker,res_ker_iff,MonoidHom.mem_ker]
  exact (s.even g).symm

end

theorem cross_kernel {J : Type*} [Group J] {f : J →* Side} {x : J}
    (h : f x = cross) : f.ker ⊓ zpowers x = zpowers (x^2) := by
  apply le_antisymm
  · rintro y ⟨hy,⟨n,rfl⟩⟩
    change x ^ n ∈ f.ker at hy
    rw [MonoidHom.mem_ker,map_zpow,h,← orderOf_dvd_iff_zpow_eq_one,
      show orderOf cross = 2 from orderOf_eq_prime (by rw [sq]; rfl) (by decide)] at hy
    obtain ⟨m,rfl⟩ := hy
    exact ⟨m,by simp only [zpow_mul,zpow_natCast]⟩
  apply zpowers_le.mpr
  exact ⟨by change f (x^2) = 1;rw [map_pow,h,sq]; rfl,pow_mem (mem_zpowers x) _⟩

variable [FiniteDimensional F V] [FiniteDimensional E V] [IsGalois F E]

omit [IsScalarTower C F E] in
theorem inertia_plain (h : inertia F W = zpowers g) {x : Gal(V/E)}
    (hx : forget F E V x = g) : inertia E W = zpowers x := by
  apply Subgroup.map_injective (f:=forget F E V) forget_inj
  rw [← inertia_intersection,h,mapped_zpowers,hx]
  exact inf_eq_right.mpr (zpowers_le.mpr (res_ker_iff.mpr ⟨_,hx⟩))

omit [IsScalarTower C F E] in
theorem inertia_cross (s : Two (forget F E V) χ t) (h : inertia F W = zpowers g)
    (hg : χ g = cross) {x : Gal(V/E)} (hx : forget F E V x = g^2) :
    inertia E W = zpowers x := by
  apply Subgroup.map_injective (f:=forget F E V) forget_inj
  rw [← inertia_intersection,h,mapped_zpowers,hx,two_ker s,cross_kernel hg]

end

/-! ## Places on an intermediate double cover -/

variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional E V]

omit [IsScalarTower C F E] in
theorem same_side (s : Two (forget F E V) χ t) {a b : Gal(V/F)}
    (he : χ a = χ b) (W : Place C V) :
    (a • W).restrict C E = (b • W).restrict C E := by
  obtain ⟨u,hu⟩ := (s.even (a*b⁻¹)).mp (by rw [map_mul,map_inv,he,mul_inv_cancel];rfl)
  calc
    _ = ((forget F E V u) • (b • W)).restrict C E := by rw [hu,mul_smul,inv_smul_smul]
    _ = _ := Place.restrict_smul u (b • W)

variable [FiniteDimensional F V] [IsGalois F V]

omit [IsScalarTower C F E] in
theorem either_side (s : Two (forget F E V) χ t) {W W' : Place C V}
    (h : W.restrict C F = W'.restrict C F) :
    W'.restrict C E = W.restrict C E ∨ W'.restrict C E = (t • W).restrict C E := by
  obtain ⟨a,rfl⟩ := Place.exists_smul_eq_of_restrict_eq h
  cases ha : χ a
  · left
    simpa only [one_smul] using same_side s (b:=1) (ha.trans (map_one χ).symm) W
  exact Or.inr (same_side s (ha.trans s.odd.symm) W)

variable [IsAlgClosed C] [IsGalois E V]

omit [IsScalarTower C F E] [IsGalois F V] in
theorem one_lift (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) :
    (t • W).restrict C E = W.restrict C E ↔ χ g = cross := by
  rw [inertia_stab hv] at hi
  constructor
  · intro he
    obtain ⟨u,hu⟩ := Place.exists_smul_eq_of_restrict_eq he.symm
    have hm : (forget F E V u)⁻¹ * t ∈ zpowers g := by
      rw [← hi,MulAction.mem_stabilizer_iff,mul_smul,← hu]
      exact inv_smul_smul (forget F E V u) W
    cases hg : χ g
    · have hk : zpowers g ≤ χ.ker := zpowers_le.mpr hg
      have hx := MonoidHom.mem_ker.mp (hk hm)
      rw [map_mul,map_inv,s.on_subgroup,s.odd] at hx
      exact hx.symm
    rfl
  intro hg
  have hfix : g • W = W :=
    MulAction.mem_stabilizer_iff.mp (hi.symm ▸ mem_zpowers g)
  rw [same_side s (s.odd.trans hg.symm) W,hfix]

open scoped Classical

def lifts (E : Type) [Field E] [Algebra C E] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] (t : Gal(V/F)) (W : Place C V) : Finset (Place C E) :=
  {W.restrict C E,(t • W).restrict C E}

variable [FiniteDimensional F E]

omit [IsAlgClosed C] [IsGalois E V] in
theorem mem_lifts (s : Two (forget F E V) χ t) (hv : IsFunctionField C V) {P : Place C E} :
    P ∈ lifts E t W ↔ P.restrict C F = W.restrict C F := by
  rw [lifts,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl) <;> rw [Place.restrict_restrict]
    exact Place.restrict_smul t W
  intro he
  obtain ⟨W',rfl⟩ := Place.restrict_surjective hv P
  rw [Place.restrict_restrict] at he
  exact either_side s he.symm

end AWC.Arithmetic
