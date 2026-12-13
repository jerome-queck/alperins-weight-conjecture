module

public import AWC.PlaceStabilizer

/-! # The two cosets and the cyclic groups at the two kinds of points -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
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

end AWC.Arithmetic
