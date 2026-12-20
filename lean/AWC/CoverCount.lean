-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GeometricInertia
public import AWC.GeometricRestriction
public import AWC.BranchIndex
public import Mathlib.Data.FunLike.Fintype

/-! # Counting covers after extending the constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic

/-! ## Inertia groups commute with algebraic extension of constants -/

section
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

end

/-! ## The action on the set of geometric quotients with prescribed ramification -/

section
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
open TauCeti Module
variable [FiniteDimensional B U] {V : Place K U}

/-- Inertia is trivial away from a mark. At a mark we test its order with P. -/
def inertiaTest (P : ℕ → Prop) (marked : Prop) (e : ℕ) : Prop :=
  (marked → P e) ∧ (¬marked → e = 1)

def Permits (P : ℕ → Prop) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  ∀ W : Place K U,
    inertiaTest P (W.restrict K B ∈ T) (Nat.card ((localGroup B W).map φ))

/-- Descent uses only divisibility at the marks. -/
abbrev Permitted (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  Permits (p ∣ ·) T φ

def Onto (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  Surjective φ ∧ Permitted p T φ

/-- The unweighted count prescribes a nontrivial p-power at every mark. -/
def powerOrder (p e : ℕ) : Prop := ∃ a : ℕ, e = p^(a+1)

def Admissible (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  Surjective φ ∧ Permits (powerOrder p) T φ

theorem Admissible.onto {T : Finset (Place K B)} {φ : geometric K B U →* G}
    (h : Admissible p T φ) : Onto p T φ := by
  refine ⟨h.1, fun W => ⟨fun hW => ?_, (h.2 W).2⟩⟩
  obtain ⟨a,ha⟩ := (h.2 W).1 hW
  rw [ha,pow_succ]
  exact dvd_mul_left _ _

abbrev Presentations (p : ℕ) (T : Finset (Place K B)) (U : Type) (G : Type*) [Field U]
    [Algebra K U] [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U] [Group G] :=
  {φ : geometric K B U →* G // Admissible p T φ}

theorem local_conj (h : Extends τ θ) (ht : Extends τ β) (V : Place K U) :
    (localGroup B V).map (geomConj h ht).toMonoidHom =
      localGroup B (Place.equivOfRingEquiv β τ ht V) := by
  ext g
  obtain ⟨f,rfl⟩ := (geomConj h ht).surjective g
  rw [show (geomConj h ht) f ∈ (localGroup B V).map (geomConj h ht).toMonoidHom ↔
    f ∈ localGroup B V from ⟨by rintro ⟨x,hx,he⟩;exact (geomConj h ht).injective he ▸ hx,
      fun hf => ⟨_,hf,rfl⟩⟩]
  change f.val ∈ inertia B V ↔ (geomConj h ht f).val ∈ inertia B _
  rw [inertia_iff,inertia_iff]
  simp only [geomConj_val,overConj_apply,Place.valuation_equivOfRingEquiv,map_sub,τ.symm_apply_apply]
  exact and_congr τ.symm.surjective.forall τ.symm.surjective.forall

variable {T : Finset (Place K B)}

theorem permitted_inclusion (H : Subgroup G) (φ : geometric K B U →* H) :
    Permitted p T (H.subtype.comp φ) ↔ Permitted p T φ := by
  simp only [Permitted,Permits,← Subgroup.map_map,Subgroup.card_map_of_injective H.subtype_injective]

theorem permits_move {P : ℕ → Prop} (hs : Extends θ β) (ht : ∀ W : Place K B,
    Place.equivOfRingEquiv β θ hs W ∈ T ↔ W ∈ T)
    (h : Extends τ θ) {φ : geometric K B U →* G} (ha : Permits P T φ) :
    Permits P T (φ.comp (geomConj h (h.trans hs)).toMonoidHom) := by
  intro W
  rw [← Subgroup.map_map,local_conj]
  have hh := ha (Place.equivOfRingEquiv β τ (h.trans hs) W)
  rw [restrict_move (h.trans hs) h hs,ht] at hh
  exact hh

theorem admissible_stable (hθ : Extends θ β)
    (he : ∀ i : ℕ, ∀ V : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hθ.pow i) V ∈ T ↔ V ∈ T) :
    Stable θ β (Admissible (U:=U) (G:=G) p T) := by
  rintro i η h ht φ ⟨ho,ha⟩
  exact ⟨ho.comp (geomConj h ht).surjective, permits_move (hθ.pow i) (he i) h ha⟩

end

/-! ## Counting quotients over the algebraic closure of the constants -/

open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable {G : Type*} [Group G] {p : ℕ}

scoped instance finite_homs (H G : Type*) [Group H] [Group G] [Finite H] [Finite G] :
    Finite (H →* G) := FunLike.finite _

section
variable [Algebra C E] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V]

def AcceptsOrders (P : ℕ → Prop) (T : Finset (Place C E)) (φ : Gal(V/E) →* G) : Prop :=
  ∀ W : Place C V, inertiaTest P (W.restrict C E ∈ T) (Nat.card ((inertia E W).map φ))

abbrev MapsWith (P : ℕ → Prop) (T : Finset (Place C E)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra E V] [IsScalarTower C E V] [FiniteDimensional E V] [Group G] :=
  {φ : Gal(V/E) →* G // AcceptsOrders P T φ}

def Qualifies (p : ℕ) (T : Finset (Place C E)) (φ : Gal(V/E) →* G) :=
  Surjective φ ∧ AcceptsOrders (powerOrder p) T φ

abbrev Covers (p : ℕ) (T : Finset (Place C E)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra E V] [IsScalarTower C E V] [FiniteDimensional E V] [Group G] :=
  {φ : Gal(V/E) →* G // Qualifies p T φ}

/-- Every sufficiently large finite Galois extension gives the same count. -/
def StableCount (p : ℕ) (G : Type*) [Group G] (D : Finset (Place C E)) (m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L),
    ∀ (V : Type) [Field V] [Algebra E V] [Algebra C V] [IsScalarTower C E V]
      [FiniteDimensional E V] [IsGalois E V] [Algebra L V] [IsScalarTower E L V],
      Nat.card (Covers p D V G) = m

end

variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]
variable {T : Finset (Place K B)} {D : Finset (Place C E)}

/-- Precomposition with the geometric Galois group isomorphism. -/
def reindex (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤) :
    (geometric K B U →* G) ≃ (Gal(V/E) →* G) where
  toFun φ := φ.comp (geometricEquiv (K:=K) he hv).toMonoidHom
  invFun ψ := ψ.comp (geometricEquiv (K:=K) he hv).symm.toMonoidHom
  left_inv _ := MonoidHom.ext fun x => by simp
  right_inv _ := MonoidHom.ext fun x => by simp

theorem permits_iff (P : ℕ → Prop) [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) (φ : geometric K B U →* G) :
    Permits P T φ ↔ AcceptsOrders P D (reindex he hv φ) := by
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) hv
  let _ := IsScalarTower.to₁₂₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K C E V
  let _ : Algebra.IsIntegral B V := Algebra.IsIntegral.trans E
  rw [AcceptsOrders,Permits,(Place.restrict_surjective (k:=K) (F:=U)
    (show IsFunctionField C V from h.finite_extension)).forall]
  refine forall_congr' fun W => ?_
  simp only [reindex, Equiv.coe_fn_mk, ← Subgroup.map_map, pull_inertia, hd,
    Place.restrict_restrict]

def coverEquiv [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) :
    Presentations p T U G ≃ Covers p D V G :=
  Equiv.subtypeEquiv (reindex he hv) fun φ => by
    refine and_congr ?_ (permits_iff (powerOrder p) h he hv hd φ)
    refine ⟨fun ho => ho.comp (geometricEquiv (K:=K) he hv).surjective, fun ho y => ?_⟩
    obtain ⟨x,hx⟩ := ho y
    exact ⟨_,hx⟩

end AWC.Arithmetic
