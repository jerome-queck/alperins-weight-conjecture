module

public import AWC.SurfacePlaces
public import AWC.PlaceStabilizer

/-! # Pullback by a right action on a compact Riemann surface -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Module Set TauCeti RiemannSurface MeromorphicFunction AWC.Sphere
open scoped Manifold Topology
variable {X H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [Group H]
local notation "M" => MeromorphicFunction X

structure Action (b : FiniteHolomorphicMap X (OnePoint ℂ)) (H : Type) [Group H] where
  d : H → X → X
  one : ∀ x, d 1 x = x
  mul : ∀ g h x, d (g*h) x = d h (d g x)
  smooth : ∀ h, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (d h)
  over : ∀ h x, b (d h x) = b x

namespace Action
variable {b : FiniteHolomorphicMap X (OnePoint ℂ)} (a : Action b H)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 X] in
theorem nonconstant (g : H) : ∃ x y, a.d g x ≠ a.d g y := by
  obtain ⟨x,y,h⟩ := b.nonconstant
  exact ⟨x,y,fun e => h ((a.over g x).symm.trans ((congrArg b e).trans (a.over g y)))⟩

def act (g : H) := comapₐ (a.d g) (a.smooth g) (a.nonconstant g)

omit [T2Space X] [CompactSpace X] in
theorem act_apply (g : H) (f : M) (x : X) : a.act g f x = f (a.d g x) := by
  rw [act,comapₐ_apply,comap_apply]

variable [Algebra Base (MeromorphicFunction X)]
  (hb : algebraMap Base (MeromorphicFunction X) = (pull b).toRingHom)

def gal (hb : algebraMap Base M = (pull b).toRingHom) (g : H) : Gal(M/Base) where
  toFun := a.act g
  invFun := a.act g⁻¹
  left_inv f := MeromorphicFunction.ext fun x => by
    rw [act_apply,act_apply,← a.mul,inv_mul_cancel,a.one]
  right_inv f := MeromorphicFunction.ext fun x => by
    rw [act_apply,act_apply,← a.mul,mul_inv_cancel,a.one]
  map_mul' := map_mul (a.act g)
  map_add' := map_add (a.act g)
  commutes' r := by
    rw [hb]
    apply MeromorphicFunction.ext
    intro x
    change a.act g (pull b r) x = pull b r x
    rw [act_apply,pull_apply,pull_apply,a.over]

def ρ (hb : algebraMap Base M = (pull b).toRingHom) : H →* Gal(M/Base) where
  toFun := a.gal hb
  map_one' := by
    apply AlgEquiv.ext
    intro f
    apply MeromorphicFunction.ext
    intro x
    change a.act 1 f x = f x
    rw [act_apply,a.one]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro f
    apply MeromorphicFunction.ext
    intro x
    change a.act (g*h) f x = a.act g (a.act h f) x
    rw [act_apply,act_apply,act_apply,a.mul]

omit [T2Space X] [CompactSpace X] in
theorem ρ_apply (g : H) (f : M) (x : X) : a.ρ hb g f x = f (a.d g x) :=
  a.act_apply g f x

theorem faithful {x : X} (hx : Injective (fun g => a.d g x)) : Injective (a.ρ hb) := by
  intro g h he
  apply hx
  by_contra hn
  obtain ⟨f,hf⟩ := separates hn
  exact hf ((a.ρ_apply hb g f x).symm.trans (he ▸ a.ρ_apply hb h f x))

variable [IsScalarTower ℂ Base (MeromorphicFunction X)] [FiniteDimensional Base (MeromorphicFunction X)]

theorem stabilizer {x : X} (hx : Injective (fun g => a.d g x))
    (hs : Surjective (a.ρ hb)) (hf : IsFunctionField ℂ M) :
    Arithmetic.inertia Base (placeAt hf x) = ⊥ := by
  rw [Arithmetic.inertia_stab hf]
  refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
  obtain ⟨k,rfl⟩ := hs g
  have he := MulAction.mem_stabilizer_iff.mp hg
  obtain ⟨f,hf'⟩ := single_pole x
  have hm : (a.ρ hb k) f ∉ (a.ρ hb k • placeAt hf x).integers := by
    rw [Place.mem_integers_smul_iff,AlgEquiv.symm_apply_apply,mem_placeAt]
    exact not_not.mpr ((hf' x).mpr rfl)
  rw [he,mem_placeAt,ρ_apply,not_not,hf'] at hm
  have h : k = 1 := hx (hm.trans (a.one x).symm)
  rw [h,map_one]

end Action
end AWC.Surface
