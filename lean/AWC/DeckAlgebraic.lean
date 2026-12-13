module

public import AWC.DeckDegree

/-! # From a regular analytic cover to a Galois extension unramified off the marks -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Module Set TauCeti RiemannSurface MeromorphicFunction AWC.Sphere
open scoped Manifold Topology
variable {X H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [Group H]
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
