-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.UniversalDeck
public import AWC.SphereAtlas
public import AWC.SphereGenerators
public import AWC.SphereComparison
public import AWC.DeckExtend
public import AWC.FillingTheorem

/-! # Existence of sufficiently large covers, reduced to filling punctures -/

@[expose] public section
noncomputable section
namespace AWC.Sphere

theorem systems : Arithmetic.Systems ℂ Base := atlases.systems

end AWC.Sphere

namespace AWC.Surface
open Set Function AWC.Sphere TauCeti

theorem existence_of_filling (hf : Filling) : SphereExistence := by
  classical
  intro W _ _
  apply large_of_realized
  intro S₀
  let T := some ⁻¹' (point.symm '' (S₀ : Set (Place ℂ Base)))
  have ht : T.Finite := (S₀.finite_toSet.image _).preimage (Option.some_injective ℂ).injOn
  obtain ⟨n,s,hs⟩ := atlases T ht
  let S := Finset.univ.image (point ∘ s.q)
  have hm (z : Option ℂ) : point z ∈ S ↔ z ∈ range s.q := by
    simp [S,range]
  have hi := (hm none).mpr ⟨_,s.infinity⟩
  obtain ⟨H,_,h,hc⟩ := regular_large s W
  refine ⟨S,H,inferInstance,?_,hi,h.realizes hf S ?_,?_⟩
  · intro P hp
    rw [← point.apply_symm_apply P,hm]
    cases he : point.symm P with
    | none => exact ⟨_,s.infinity⟩
    | some z => exact hs z ⟨P,hp,he⟩
  · intro z hz
    exact ⟨⟨z,(s.plane z).mpr (mt (hm _).mpr hz)⟩,rfl⟩
  · rw [show S.card = n+1 by
      unfold S
      rw [Finset.card_image_of_injective _ (point.injective.comp s.distinct),
        Finset.card_univ,Fintype.card_fin],Nat.add_sub_cancel]
    exact hc

end AWC.Surface

namespace AWC

/-- Existence of sphere covers with the required number of homomorphisms. -/
theorem sphere_existence : SphereExistence := Surface.existence_of_filling Surface.filling

end AWC
