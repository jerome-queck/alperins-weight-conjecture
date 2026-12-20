-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CoverCount
public import AWC.Generate

/-! # Prescribed inertia and surjective homomorphisms -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]

/-! ## Images of inertia in a tower of Galois extensions -/

section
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

end

/-! ## All homomorphisms with the prescribed inertia and their surjective part -/

variable {p n : ℕ} {G : Type*} [Group G]

section
variable [FiniteDimensional F V] {T : Finset (Place C F)}

abbrev Maps (p : ℕ) (T : Finset (Place C F)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra F V] [IsScalarTower C F V] [FiniteDimensional F V] [Group G] :=
  MapsWith (powerOrder p) T V G

theorem accepts_inclusion {P : ℕ → Prop} (H : Subgroup G) (φ : Gal(V/F) →* H) :
    AcceptsOrders P T (H.subtype.comp φ) ↔ AcceptsOrders P T φ := by
  simp only [AcceptsOrders,← Subgroup.map_map,Subgroup.card_map_of_injective H.subtype_injective]

theorem sieve_covers (p : ℕ) (T : Finset (Place C F)) (V : Type) (G : Type*)
    [Group G] [Finite G] [Field V] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] :
    sieve (fun H : Subgroup G => (Nat.card (Maps p T V H) : ℤ)) = Nat.card (Covers p T V G) := by
  let _ := finite_homs Gal(V/F) G
  have hh (H : Subgroup G) :
      (Nat.card (Maps p T V H) : ℤ) =
      Nat.card {φ : Gal(V/F) →* G // AcceptsOrders (powerOrder p) T φ ∧ φ.range ≤ H} := by
    let _ := finite_homs Gal(V/F) H
    apply restrict_count _ _ _ _ (fun f => H.subtype.comp f)
    · intro f g e
      exact MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x)
    · intro f
      constructor
      · rintro ⟨g,rfl⟩ y ⟨x,rfl⟩
        exact (g x).property
      intro h
      exact ⟨f.codRestrict H (fun x => h ⟨x,rfl⟩),rfl⟩
    exact accepts_inclusion _
  rw [funext hh,sieve_count (AcceptsOrders (powerOrder p) T) MonoidHom.range]
  apply congrArg
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun f => by
    simp only [Qualifies,Equiv.refl_apply,MonoidHom.range_eq_top,and_comm]))

end

variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]

variable [CharZero C]

def inflateOrders {P : ℕ → Prop} {T : Finset (Place C F)}
    (φ : MapsWith P T E G) : MapsWith P T V G :=
  ⟨φ.val.comp (res F E V),fun W => by
    rw [← Subgroup.map_map,res_inertia]
    have h := φ.property (W.restrict C E)
    rw [Place.restrict_restrict] at h
    exact h⟩

theorem inflateOrders_inj (P : ℕ → Prop) (T : Finset (Place C F)) :
    Injective (inflateOrders (V:=V) (G:=G) (P:=P) (T:=T) (E:=E)) := by
  intro φ ψ h
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  obtain ⟨f,rfl⟩ := AlgEquiv.restrictNormalHom_surjective V g
  exact DFunLike.congr_fun (congrArg Subtype.val h) f

theorem maps_mono [Finite G] (P : ℕ → Prop) (T : Finset (Place C F)) :
    Nat.card (MapsWith P T E G) ≤ Nat.card (MapsWith P T V G) :=
  Nat.card_le_card_of_injective _ (inflateOrders_inj P T)

end AWC.Arithmetic
