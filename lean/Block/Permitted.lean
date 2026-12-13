module

public import Block.Based

/-! # Geometric homomorphisms with prescribed restrictions on inertia -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]

def Permitted (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  ∀ W : Place K U,
    condition p (W.restrict K B ∈ T) (Nat.card ((localGroup B W).map φ))

def Onto (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  Surjective φ ∧ Permitted p T φ

theorem permitted_inclusion (H : Subgroup G) (φ : geometric K B U →* H) :
    Permitted p T (H.subtype.comp φ) ↔ Permitted p T φ := by
  simp only [Permitted,← Subgroup.map_map,Subgroup.card_map_of_injective H.subtype_injective]

theorem permitted_move (hs : Extends θ β) (ht : ∀ W : Place K B,
    Place.equivOfRingEquiv β θ hs W ∈ T ↔ W ∈ T)
    (h : Extends τ θ) {φ : geometric K B U →* G} (ha : Permitted p T φ) :
    Permitted p T (φ.comp (geomConj h (h.trans hs)).toMonoidHom) := by
  intro W
  rw [← Subgroup.map_map,local_conj]
  have hh := ha (Place.equivOfRingEquiv β τ (h.trans hs) W)
  rw [restrict_move h hs,ht] at hh
  exact hh

section

variable {C E V : Type} [Field C] [Field E] [Field V]
    [Algebra B E] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
    [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
    [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [CharZero K] [Algebra.IsAlgebraic K C] {D : Finset (Place C E)}

theorem permitted_iff [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) (φ : geometric K B U →* G) :
    Permitted p T φ ↔ Admits p D (φ.comp (geometricEquiv (K:=K) he hv).toMonoidHom) := by
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) hv
  let _ := IsScalarTower.to₁₂₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K C E V
  let _ : Algebra.IsIntegral B V := Algebra.IsIntegral.trans E
  rw [Admits,Permitted,(Place.restrict_surjective (k:=K) (F:=U)
    (show IsFunctionField C V from h.finite_extension)).forall]
  refine forall_congr' fun W => ?_
  rw [← Subgroup.map_map,pull_inertia,hd,Place.restrict_restrict,Place.restrict_restrict]

def arithmeticEquiv [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) :
    {φ : geometric K B U →* G // Permitted p T φ} ≃ MarkedMaps p D V G where
  toFun φ := ⟨_,(permitted_iff h he hv hd _).mp φ.property⟩
  invFun ψ := ⟨ψ.val.comp (geometricEquiv (K:=K) he hv).symm.toMonoidHom,
    (permitted_iff h he hv hd _).mpr (by
      convert ψ.property using 1
      ext x
      simp)⟩
  left_inv φ := Subtype.ext (MonoidHom.ext fun x => by simp)
  right_inv ψ := Subtype.ext (MonoidHom.ext fun x => by simp)

end

end AWC.Block.Marked
