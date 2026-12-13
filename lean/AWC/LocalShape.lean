module

public import AWC.QuadraticPoints

/-! # Records of local monodromy on the quadratic cover -/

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
open scoped Classical
variable [FiniteDimensional E V]

def shape (D : Finset (Place C E)) (t : Gal(V/F)) (W : Place C V) : Side → Profile
  | plain => .split (W.restrict C E ∈ D) ((t • W).restrict C E ∈ D)
  | cross => .ramified (W.restrict C E ∈ D)

omit [IsScalarTower C F E]
    [Algebra F E] [IsScalarTower F E V] in
theorem shape_side (b : Side) : (shape D t W b).side = b := by cases b <;> rfl

variable [FiniteDimensional F V] [IsGalois E V] [IsAlgClosed C]

omit [IsScalarTower C F E] in
theorem shape_numbers (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (D : Finset (Place C E)) :
    (shape D t W (χ g)).turns + (lifts E t W).card = 2 ∧
    (shape D t W (χ g)).marks = ∑ P ∈ lifts E t W, flag (P ∈ D) := by
  have he := one_lift s hv hi
  cases hg : χ g
  · have hn : W.restrict C E ≠ (t • W).restrict C E := fun hx => by
      have hz := (he.mp hx.symm).symm.trans hg
      contradiction
    simp [shape,Profile.marks,Profile.turns,Profile.left,Profile.right,Profile.side,flag,lifts,hn]
  rw [lifts,he.mpr hg]
  simp [shape,Profile.marks,Profile.turns,Profile.left,Profile.right,Profile.side,flag]

variable [IsGalois F E] [Fact p.Prime]

omit [IsScalarTower C F E] in
theorem shape_test (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (φ : Gal(V/E) →* G) (c : G) :
    (shape D t W (χ g)).allows p (s.induce φ c g) ↔
      allowedAt p D φ W ∧ allowedAt p D φ (t • W) := by
  cases hg : χ g
  · obtain ⟨x,hx⟩ := (s.even g).mp hg
    obtain ⟨y,hy⟩ := (s.even (t*g*t⁻¹)).mp (by rw [map_mul,map_mul,map_inv,hg,s.odd];rfl)
    have ht : inertia F (t • W) = zpowers (t*g*t⁻¹) := by
      rw [inertia_smul hv,hi,mapped_zpowers]
      rfl
    rw [shape,s.allows_split φ c hx hy,allowedAt_cyclic (inertia_plain hi hx),
      allowedAt_cyclic (inertia_plain ht hy)]
  obtain ⟨x,hx⟩ := (s.even (g^2)).mp (by rw [map_pow,hg,sq];rfl)
  rw [shape,s.allows_ramified φ c hg hx,allowedAt_congr hv ((one_lift s hv hi).mpr hg),
    and_self,allowedAt_cyclic (inertia_cross s hi hg hx)]

end AWC.Arithmetic
