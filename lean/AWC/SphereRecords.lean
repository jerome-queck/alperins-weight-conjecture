module

public import AWC.ShapeTotals

/-! # Counts on a double cover from a system of inertia generators downstairs -/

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
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
open scoped Classical
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

omit [IsAlgClosed C] [CharZero C] [IsGalois E V] in
theorem SphereData.off (h : SphereData (project F D) v a)
    (hw : W.restrict C F ∉ points F v) (φ : Gal(V/E) →* G) : allowedAt p D φ W := by
  have hn : W.restrict C E ∉ D := by
    intro hw'
    apply hw
    have hh := h.contains (project_mem hw')
    rw [Place.restrict_restrict] at hh
    exact hh
  have hi : inertia E W = ⊥ := by
    apply Subgroup.map_injective (f:=forget F E V) forget_inj
    rw [← inertia_intersection,h.away W hw,inf_bot_eq,Subgroup.map_bot]
  simp [allowedAt,ramifies,hn,hi]

variable [Fact p.Prime]

theorem SphereData.record (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (s : Two (forget F E V) χ t) :
    Records s p D.card a (fun i => shape D t (v i) (χ (a i)))
      (Accepts p D (V:=V) (G:=G)) := by
  have hv : IsFunctionField C V := d.top.finite_extension
  obtain ⟨ht,hm⟩ := h.totals d s hv
  refine ⟨ht,hm,fun i => shape_side _,fun φ c => ?_⟩
  simp_rw [fun i => shape_test (D:=D) (p:=p) s hv (h.cyclic i) φ c]
  constructor
  · exact fun hh i => ⟨hh _,hh _⟩
  intro hh W
  by_cases hw : W.restrict C F ∈ points F v
  · obtain ⟨i,hi⟩ := mem_labels.mp hw
    rcases either_side s hi with hw'|hw'
    · exact (allowedAt_congr hv hw').mpr (hh i).1
    exact (allowedAt_congr hv hw').mpr (hh i).2
  exact h.off hw φ

variable [Finite G]

theorem SphereData.upper (h : SphereData (project F D) v a) (d : DoubleCover C F E) :
    Nat.card (Maps p D V G) ≤ allCount p D.card G := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  exact (h.record d s).upper h.toLoops

theorem SphereData.count (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (hf : Realizes a (Double G)) :
    Nat.card (Maps p D V G) = allCount p D.card G := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  exact (h.record d s).exact_count h.toLoops hf

end AWC.Arithmetic
