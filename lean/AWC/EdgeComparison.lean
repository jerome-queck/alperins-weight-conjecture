module

public import AWC.SideLimits
public import AWC.InertiaGenerator

/-! # Changes of branches across a cut and the corresponding stabilizer -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Arithmetic Subgroup
variable {V : Type} [Field V] [Algebra Base V] [Algebra ℂ V] [IsScalarTower ℂ Base V]
    [FiniteDimensional Base V] {q : Option ℂ} {P : Place ℂ V} {g : Gal(V/Base)}
variable {U D : Set ℂ} {b : Model V (side q U)} {d : Model V (side q D)}
    {k k' : Gal(V/Base)}

def Edge (b : Model V (side q U)) (d : Model V (side q D)) (k : Gal(V/Base)) : Prop :=
  ∃ r : Filter ℂ, r.NeBot ∧ r ≤ side q U ∧ r ≤ side q D ∧ ∀ x, d.val x =ᶠ[r] b.val (k x)

variable [NeBot (side q U)] [NeBot (side q D)]

omit [Algebra ℂ V] [IsScalarTower ℂ Base V] in
theorem Edge.tends (h : Edge b d k) (hu : ConnectedBasis (side q U))
    (hd : ConnectedBasis (side q D)) (x : V) (w : ℂ) :
    Tendsto (d.val x) (side q D) (𝓝 w) ↔ Tendsto (b.val (k x)) (side q U) (𝓝 w) := by
  obtain ⟨r,_,hr,ht,he⟩ := h
  exact ⟨fun hx => (b.limits (side_le _ _) hu _).force hr ((hx.mono_left ht).congr' (he x)),
    fun hx => (d.limits (side_le _ _) hd _).force ht ((hx.mono_left hr).congr' (he x).symm)⟩

theorem Edge.inertia (h : Edge b d k) (h' : Edge b d k')
    (hu : ConnectedBasis (side q U)) (hd : ConnectedBasis (side q D))
    (hp : d.toValues.AtPlace P) : k⁻¹ * k' ∈ Arithmetic.inertia Base P := by
  have hg (x : V) : P.valuation ((k⁻¹ * k') x) ≤ 1 ↔ P.valuation x ≤ 1 := by
    rw [hp,hp]
    refine exists_congr fun w => ?_
    rw [h.tends hu hd,h'.tends hu hd x]
    change Tendsto (b.val (k (k.symm (k' x)))) _ _ ↔ _
    rw [k.apply_symm_apply]
  have hf : IsFunctionField ℂ V := (IsFunctionField.ratFunc ℂ).finite_extension
  rw [inertia_stab hf,MulAction.mem_stabilizer_iff]
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_smul_iff,Place.mem_integers_iff,Place.mem_integers_iff,
    ← hg ((k⁻¹ * k').symm x),AlgEquiv.apply_symm_apply]

end AWC.Sphere
