module

public import AWC.GeometricInertia
public import AWC.BranchIndex

/-! # The action on the set of geometric quotients with prescribed ramification -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
open TauCeti Module
variable [FiniteDimensional B U] {V : Place K U}

def ramifies (p : ℕ) (marked : Prop) (e : ℕ) :=
  (marked → ∃ a : ℕ, e = p^(a+1)) ∧ (¬marked → e = 1)

def Admissible (p : ℕ) (T : Finset (Place K B)) (φ : geometric K B U →* G) : Prop :=
  Surjective φ ∧ ∀ V : Place K U,
    ramifies p (Place.restrict K B V ∈ T) (Nat.card ((localGroup B V).map φ))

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

theorem admissible_stable (hθ : Extends θ β)
    (he : ∀ i : ℕ, ∀ V : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hθ.pow i) V ∈ T ↔ V ∈ T) :
    Stable θ β (Admissible (U:=U) (G:=G) p T) := by
  rintro i η h ht φ ⟨ho,ha⟩
  refine ⟨ho.comp (geomConj h ht).surjective,fun V => ?_⟩
  rw [← Subgroup.map_map,local_conj]
  have hh := ha (Place.equivOfRingEquiv (β^i) η ht V)
  rw [restrict_move h (hθ.pow i),he] at hh
  exact hh

end AWC.Arithmetic
