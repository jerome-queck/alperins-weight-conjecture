module

public import Block.MarkedMaps

/-! # A bound for homomorphisms with the required inertia -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets AWC.Sheets.Side
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

omit [IsScalarTower C F E] [CharZero C] [FiniteDimensional F E] [IsGalois F V] in
theorem shape_iff (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (φ : Gal(V/E) →* G) (c : G) :
    allows p (shape D t W (χ g)) (s.induce φ c g) ↔
      above p D φ W ∧ above p D φ (t • W) := by
  cases hg : χ g
  · obtain ⟨x,hx⟩ := (s.even g).mp hg
    obtain ⟨y,hy⟩ := (s.even (t*g*t⁻¹)).mp (by rw [map_mul,map_mul,map_inv,hg,s.odd];rfl)
    have ht : inertia F (t • W) = zpowers (t*g*t⁻¹) := by
      rw [inertia_smul hv,hi,mapped_zpowers]
      rfl
    rw [shape,induced_split s φ c hx hy,above_cyclic (inertia_plain hi hx),
      above_cyclic (inertia_plain ht hy)]
  obtain ⟨x,hx⟩ := (s.even (g^2)).mp (by rw [map_pow,hg,sq];rfl)
  rw [shape,induced_ramified s φ c hg hx,above_congr hv ((one_lift s hv hi).mpr hg),
    and_self,above_cyclic (inertia_cross s hi hg hx)]

omit [IsAlgClosed C] [CharZero C] [IsGalois E V] in
theorem off (h : SphereData (Arithmetic.project F D) v a)
    (hw : W.restrict C F ∉ points F v) (φ : Gal(V/E) →* G) : above p D φ W := by
  have hn : W.restrict C E ∉ D := by
    intro hw'
    apply hw
    have hh := h.contains (project_mem hw')
    rw [Place.restrict_restrict] at hh
    exact hh
  have hi : inertia E W = ⊥ := by
    apply Subgroup.map_injective (f:=forget F E V) forget_inj
    rw [← inertia_intersection,h.away W hw,inf_bot_eq,Subgroup.map_bot]
  simp [above,condition,hn,hi]

theorem record (h : SphereData (Arithmetic.project F D) v a) (d : DoubleCover C F E)
    (s : Two (forget F E V) χ t) :
    Chart s p D.card a (fun i => shape D t (v i) (χ (a i)))
      (Admits p D (V:=V) (G:=G)) := by
  have hv : IsFunctionField C V := d.top.finite_extension
  obtain ⟨ht,hm⟩ := h.totals d s hv
  refine ⟨ht,hm,fun i => shape_side _,fun φ c => ?_⟩
  simp_rw [fun i => shape_iff (D:=D) (p:=p) s hv (h.cyclic i) φ c]
  constructor
  · exact fun hh i => ⟨hh _,hh _⟩
  intro hh W
  by_cases hw : W.restrict C F ∈ points F v
  · obtain ⟨i,hi⟩ := mem_labels.mp hw
    rcases either_side s hi with hw'|hw'
    · exact (above_congr hv hw').mpr (hh i).1
    exact (above_congr hv hw').mpr (hh i).2
  exact off h hw φ

variable [Finite G]

theorem upper (h : SphereData (Arithmetic.project F D) v a) (d : DoubleCover C F E) :
    Nat.card (MarkedMaps p D V G) ≤ count p D.card G := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  have hh := record (G:=G) (p:=p) h d s
  have he := hh.bound h.toLoops
  rw [Nat.card_prod,array_size _ hh.turns hh.marks] at he
  exact Nat.le_of_mul_le_mul_left he Nat.card_pos

theorem full (h : SphereData (Arithmetic.project F D) v a) (d : DoubleCover C F E)
    (hf : Realizes a (Double G)) :
    Nat.card (MarkedMaps p D V G) = count p D.card G := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  have hh := record (G:=G) (p:=p) h d s
  have he := hh.exact_size h.toLoops hf
  rw [Nat.card_prod,array_size _ hh.turns hh.marks] at he
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos he

end AWC.Block.Marked
