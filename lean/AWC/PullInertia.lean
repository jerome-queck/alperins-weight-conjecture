module

public import AWC.GeometricInertia
public import AWC.GeometricRestriction

/-! # Inertia groups commute with algebraic extension of constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]

theorem inertia_card [Algebra K B] [Algebra B U] [Algebra K U]
    [IsScalarTower K B U] [FiniteDimensional B U] [IsGalois B U] [CharZero K]
    (W : Place K U) : Nat.card (inertia B W) = Place.ramificationIdx B W := by
  let _ : CharZero (W.restrict K B).ResidueField := Algebra.charZero_of_charZero K _
  rw [← finrank_fixedField_eq_card,inertia,fixedField_fixingSubgroup,Place.finrank_inertiaField]

theorem inertia_down [Algebra K B] [Algebra C E] [Algebra B U] [Algebra E V] [Algebra K U] [Algebra K C] [Algebra C V]
    [Algebra U V] [Algebra K V] [IsScalarTower K U V] [IsScalarTower K C V]
    [IsScalarTower K B U] [IsScalarTower C E V]
    [Algebra.IsIntegral U V] [FiniteDimensional B U] [FiniteDimensional E V]
    {g : Gal(V/E)} {f : Gal(U/B)} {W : Place C V}
    (h : ∀ x, algebraMap U V (f x) = g (algebraMap U V x)) (hg : g ∈ inertia E W) :
    f ∈ inertia B (W.restrict K U) := by
  have hw := (Place.restrict_eq_iff_isEquiv_comap K U W _).mp rfl
  obtain ⟨hd,hi⟩ := inertia_iff.mp hg
  apply inertia_iff.mpr
  constructor
  · intro x
    have he : (W.valuation.comap (algebraMap U V)) (f x) =
        (W.valuation.comap (algebraMap U V)) x := by simp only [Valuation.comap_apply,h,hd]
    exact le_antisymm (hw.le_iff_le.mp he.le) (hw.le_iff_le.mp he.ge)
  · intro x hx
    apply hw.lt_one_iff_lt_one.mp
    rw [Valuation.comap_apply,map_sub,h]
    exact hi _ (hw.le_one_iff_le_one.mpr hx)

variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]

theorem pull_inertia [Algebra.IsIntegral U V] (he : constantCompositum B C E = ⊤)
    (hv : constantCompositum U C V = ⊤) (W : Place C V) :
    (inertia E W).map (geometricEquiv (K:=K) he hv).toMonoidHom =
      localGroup B (W.restrict K U) := by
  have hi : Nat.card (localGroup B (W.restrict K U)) = Nat.card (inertia B (W.restrict K U)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_geometric _)).toEquiv
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨g,hg,rfl⟩
    exact inertia_down (pull_apply (K:=K) (C:=C) (B:=B) (U:=U) g) hg
  let _ := Algebra.charZero_of_charZero K C
  rw [hi,Subgroup.card_map_of_injective (f:=(geometricEquiv (K:=K) he hv).toMonoidHom)
    (geometricEquiv (K:=K) he hv).injective,
    inertia_card,inertia_card]
  have e := Place.ramificationIdx_restrict_mul (F₀:=B) (F₁:=U) (k₁:=K) W
  rw [Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) hv,one_mul,
    Place.ramificationIdx_restrict_mul (F₁:=E) (k₁:=C),
    Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) he,mul_one] at e
  exact e.ge

end AWC.Arithmetic
