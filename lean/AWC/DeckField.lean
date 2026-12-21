-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SurfacePlaces
public import AWC.SphereExistence

/-! # Pullback by a right action on a compact Riemann surface -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Module Set TauCeti RiemannSurface MeromorphicFunction AWC.Sphere
open scoped Manifold Topology
variable {X H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [Group H]

section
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

def act (g : H) := MeromorphicFunction.comap (a.d g) (a.smooth g) (a.nonconstant g)

omit [T2Space X] [CompactSpace X] in
theorem act_apply (g : H) (f : M) (x : X) : a.act g f x = f (a.d g x) := by
  rw [act, MeromorphicFunction.comap_apply]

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
  map_smul' r f := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hb]
    apply congrArg (· * a.act g f)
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

end

/-! ## The degree and Galois group of a regular analytic cover -/

section
local notation "M" => MeromorphicFunction X

theorem card_aut_bound (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] :
    Nat.card Gal(L/F) ≤ finrank F L := by
  rw [← Subgroup.card_top (G := Gal(L/F)), ← IntermediateField.finrank_fixedField_eq_card,
    ← finrank_mul_finrank F (IntermediateField.fixedField (⊤ : Subgroup Gal(L/F))) L]
  exact Nat.le_mul_of_pos_left _ finrank_pos

theorem full_action {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (ρ : H →* Gal(L/F)) (hi : Injective ρ) (hd : finrank F L = Nat.card H) :
    IsGalois F L ∧ Bijective ρ := by
  have hc := le_antisymm (card_aut_bound F L) (hd.trans_le (Nat.card_le_card_of_injective ρ hi))
  exact ⟨IsGalois.of_card_aut_eq_finrank F L hc,
    (Nat.bijective_iff_injective_and_card ρ).mpr ⟨hi,(hc.trans hd).symm⟩⟩

theorem rank [Algebra Base (MeromorphicFunction X)] (b : FiniteHolomorphicMap X (OnePoint ℂ))
    (hb : algebraMap Base M = (pull b).toRingHom) :
    finrank Base M = degree b := by
  obtain ⟨v,hv⟩ := b.finite_branchValues.exists_notMem
  exact finrank_ratFunc_eq_degree_of_pairwise_separated_fiber b hb hv (fun _ _ _ _ h => separates h)

def Ordinary (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H) (z : ℂ) : Prop :=
  Nat.card (b ⁻¹' {(z : OnePoint ℂ)}) = Nat.card H ∧
    ∀ x, b x = z → Injective (fun g => a.d g x)

omit [T2Space X] [ConnectedSpace X] in
theorem generic_point (b : FiniteHolomorphicMap X (OnePoint ℂ)) (S : Finset (Place ℂ Base)) :
    ∃ z : ℂ, point (some z) ∉ S ∧ (z : OnePoint ℂ) ∉ b.branchValues := by
  have h := S.finite_toSet.preimage (point.injective.comp (Option.some_injective ℂ)).injOn
  have h' := b.finite_branchValues.preimage (OnePoint.coe_injective (X:=ℂ)).injOn
  obtain ⟨z,hz⟩ := (h.union h').exists_notMem
  exact ⟨z,fun e => hz (.inl e),fun e => hz (.inr e)⟩

omit [ConnectedSpace X] in
theorem degree_generic (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H)
    {z : ℂ} (h : Ordinary b a z) (hz : (z : OnePoint ℂ) ∉ b.branchValues) :
    degree b = Nat.card H := by
  rw [← (b.card_fiber_eq_degree_iff z).mpr hz,← Set.ncard_eq_toFinset_card _ (b.finite_fiber (z : OnePoint ℂ))]
  exact h.1

def Realized (S : Finset (Place ℂ Base)) (H : Type) [Group H] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) 1 X)
    (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X)
    (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H),
    ∀ z, point (some z) ∉ S → Ordinary b a z

end

/-! ## From a regular analytic cover to a Galois extension unramified off the marks -/

local notation "M" => MeromorphicFunction X
open AWC.Arithmetic
variable {S : Finset (Place ℂ Base)}

theorem Realized.algebraic (h : Realized S H) (hi : point none ∈ S) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra Base L) (_ : Algebra ℂ L)
      (_ : IsScalarTower ℂ Base L) (_ : FiniteDimensional Base L) (_ : IsGalois Base L),
      UnramifiedAway S L ∧ Nonempty (H ≃* Gal(L/Base)) := by
  obtain ⟨Y,_,_,_,_,_,_,b,a,hb⟩ := h
  let L := MeromorphicFunction Y
  let _ : Algebra Base L := (pull b).toRingHom.toAlgebra
  have he : algebraMap Base L = (pull b).toRingHom := rfl
  let _ : IsScalarTower ℂ Base L := IsScalarTower.of_algebraMap_eq
    fun c => ((pull b).commutes c).symm
  obtain ⟨z,hz,hz'⟩ := generic_point b S
  have hd := (rank b he).trans (degree_generic b a (hb z hz) hz')
  let _ : FiniteDimensional Base L := Module.finite_of_finrank_pos
    ((degree_pos b).trans_eq (rank b he).symm)
  obtain ⟨x,hx⟩ := b.surjective z
  obtain ⟨hg,hg'⟩ := full_action (a.ρ he) (a.faithful he ((hb z hz).2 _ hx)) hd
  have hf : IsFunctionField ℂ L := (IsFunctionField.ratFunc ℂ).finite_extension
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hg,?_,
    ⟨MulEquiv.ofBijective _ hg'⟩⟩
  intro P hp
  obtain ⟨q,hq⟩ := point.surjective (P.restrict ℂ Base)
  rw [← hq] at hp
  cases q with
  | none => exact (hp hi).elim
  | some w =>
    obtain ⟨y,hy⟩ := b.surjective w
    have hs := a.stabilizer he ((hb w hp).2 _ hy) hg'.surjective hf
    obtain ⟨g,rfl⟩ := Place.exists_smul_eq_of_restrict_eq ((over hf he hy).trans hq)
    rw [inertia_smul hf,hs,Subgroup.map_bot]

theorem large_of_realized (W : Type) [Group W]
    (h : ∀ S₀ : Finset (Place ℂ Base), ∃ (S : Finset (Place ℂ Base)) (H : Type)
      (_ : Group H), S₀ ⊆ S ∧ point none ∈ S ∧ Realized S H ∧
        Nat.card W ^ (S.card-1) ≤ Nat.card (H →* W)) :
    LargeCovers ℂ Base W := by
  intro S₀
  obtain ⟨S,H,_,hs,hi,hr,hc⟩ := h S₀
  obtain ⟨L,_,_,_,_,_,_,hu,⟨e⟩⟩ := hr.algebraic hi
  exact ⟨S,L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hs,hu,hc.trans_eq (Nat.card_congr (e.monoidHomCongrLeftEquiv))⟩

end AWC.Surface
