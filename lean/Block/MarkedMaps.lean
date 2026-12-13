module

public import Block.Induced
public import AWC.SphereSystems

/-! # Ramification conditions and inflation in towers -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {p n : ℕ} {G : Type*} [Group G]

def condition (p : ℕ) (marked : Prop) (e : ℕ) : Prop :=
  (marked → p ∣ e) ∧ (¬marked → e = 1)

section
variable [FiniteDimensional F V] {T : Finset (Place C F)}

def Admits (p : ℕ) (T : Finset (Place C F)) (φ : Gal(V/F) →* G) : Prop :=
  ∀ W : Place C V,
    condition p (W.restrict C F ∈ T) (Nat.card ((inertia F W).map φ))

abbrev MarkedMaps (p : ℕ) (T : Finset (Place C F)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra F V] [IsScalarTower C F V] [FiniteDimensional F V] [Group G] :=
  {φ : Gal(V/F) →* G // Admits p T φ}

theorem admits_inclusion (H : Subgroup G) (φ : Gal(V/F) →* H) :
    Admits p T (H.subtype.comp φ) ↔ Admits p T φ := by
  simp only [Admits,← Subgroup.map_map,Subgroup.card_map_of_injective H.subtype_injective]

def above (p : ℕ) (D : Finset (Place C F)) (φ : Gal(V/F) →* G) (W : Place C V) :=
  condition p (W.restrict C F ∈ D) (Nat.card ((inertia F W).map φ))

theorem above_congr [IsAlgClosed C] [IsGalois F V] (hv : IsFunctionField C V)
    {W W' : Place C V} (h : W.restrict C F = W'.restrict C F) {φ : Gal(V/F) →* G} :
    above p T φ W ↔ above p T φ W' := by
  rw [above,above,h,inertia_image hv h]

theorem above_cyclic {W : Place C V} {φ : Gal(V/F) →* G} {x : Gal(V/F)}
    (h : inertia F W = zpowers x) : above p T φ W ↔ accept p (W.restrict C F ∈ T) (φ x) := by
  rw [above,h,mapped_zpowers,Nat.card_zpowers]
  by_cases ht : W.restrict C F ∈ T <;> simp [accept,condition,ht,orderOf_eq_one_iff]

instance finite_maps [Finite G] : Finite (MarkedMaps p T V G) :=
  let _ := finite_homs Gal(V/F) G
  inferInstanceAs (Finite (Subtype _))

end

variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]


def inflate [CharZero C] {T : Finset (Place C F)} (φ : MarkedMaps p T E G) : MarkedMaps p T V G :=
  ⟨φ.val.comp (res F E V),fun W => by
    rw [← Subgroup.map_map,res_inertia]
    have h := φ.property (W.restrict C E)
    rw [Place.restrict_restrict] at h
    exact h⟩

theorem inflate_inj [CharZero C] (p : ℕ) (T : Finset (Place C F)) :
    Injective (inflate (V:=V) (G:=G) (p:=p) (T:=T) (E:=E)) := by
  intro φ ψ h
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  obtain ⟨f,rfl⟩ := AlgEquiv.restrictNormalHom_surjective V g
  exact DFunLike.congr_fun (congrArg Subtype.val h) f

theorem increase [CharZero C] [Finite G] (p : ℕ) (T : Finset (Place C F)) :
    Nat.card (MarkedMaps p T E G) ≤ Nat.card (MarkedMaps p T V G) :=
  Nat.card_le_card_of_injective _ (inflate_inj p T)

end AWC.Block.Marked
