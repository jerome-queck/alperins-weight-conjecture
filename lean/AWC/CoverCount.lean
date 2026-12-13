module

public import AWC.PullInertia
public import AWC.MarkedQuotients

/-! # Counting quotients over the algebraic closure of the constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable {G : Type*} [Group G] {p : ℕ}

section
variable [Algebra C E] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V]

def Qualifies (p : ℕ) (T : Finset (Place C E)) (φ : Gal(V/E) →* G) :=
  Surjective φ ∧ ∀ W : Place C V,
    ramifies p (W.restrict C E ∈ T) (Nat.card ((inertia E W).map φ))

abbrev Covers (p : ℕ) (T : Finset (Place C E)) (V : Type) (G : Type*) [Field V]
    [Algebra C V] [Algebra E V] [IsScalarTower C E V] [FiniteDimensional E V] [Group G] :=
  {φ : Gal(V/E) →* G // Qualifies p T φ}

instance finite_covers [Finite G] (T : Finset (Place C E)) :
    Finite (Covers p T V G) := by
  let _ : Finite (Gal(V/E) →* G) :=
    Finite.of_injective (fun f : Gal(V/E) →* G => (f : Gal(V/E) → G)) DFunLike.coe_injective
  exact Subtype.finite

end

variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]
variable {T : Finset (Place K B)} {D : Finset (Place C E)}

theorem admissible_iff [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) (φ : geometric K B U →* G) :
    Admissible p T φ ↔ Qualifies p D (φ.comp (geometricEquiv (K:=K) he hv).toMonoidHom) := by
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) hv
  let _ := IsScalarTower.to₁₂₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K C E V
  let _ : Algebra.IsIntegral B V := Algebra.IsIntegral.trans E
  have hi := (geometricEquiv (K:=K) he hv).surjective
  rw [Qualifies,Admissible,(Place.restrict_surjective (k:=K) (F:=U)
    (show IsFunctionField C V from h.finite_extension)).forall]
  refine and_congr ⟨fun ho => ho.comp hi,fun ho y => ?_⟩ (forall_congr' fun W => ?_)
  · obtain ⟨x,hx⟩ := ho y
    exact ⟨_,hx⟩
  rw [← Subgroup.map_map,pull_inertia,hd,Place.restrict_restrict,Place.restrict_restrict]

def coverEquiv [Algebra.IsIntegral B E] (h : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) :
    Presentations p T U G ≃ Covers p D V G where
  toFun φ := ⟨_,(admissible_iff h he hv hd _).mp φ.property⟩
  invFun ψ := ⟨ψ.val.comp (geometricEquiv (K:=K) he hv).symm.toMonoidHom,
    (admissible_iff h he hv hd _).mpr (by
      convert ψ.property using 1
      ext x
      simp)⟩
  left_inv φ := Subtype.ext (MonoidHom.ext fun x => by simp)
  right_inv ψ := Subtype.ext (MonoidHom.ext fun x => by simp)

end AWC.Arithmetic
