module

public import AWC.QuadraticKernel

/-! # Places on an intermediate double cover -/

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
