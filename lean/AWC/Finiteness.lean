-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Definitions
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.Jacobson.Semiprimary

/-! Faithfulness of the class counts. In particular, neither Nat.card in the
statement can return zero by the infinite-type convention. -/

@[expose] public section

noncomputable section
namespace AWC
open scoped MonoidAlgebra

universe u
variable {k G : Type u} [Field k] [Group G]

theorem Irrep.cls_eq_of_linearEquiv {S T : Irrep k G}
    (e : S.ρ.asModule ≃ₗ[k[G]] T.ρ.asModule) : S.cls = T.cls := by
  let f := (Representation.IntertwiningMap.equivLinearMapAsModule S.ρ T.ρ).symm e.toLinearMap
  have hb : Function.Bijective f := e.bijective
  exact (Irrep.cls_eq_iff _ _).mpr ⟨f.ofBijective hb⟩

section Head
variable (R : Type u) [Ring R] [IsArtinianRing R]

/-- The semisimple head of the left regular module. -/
abbrev Head := R ⧸ Module.jacobson R R

instance headSemisimple : IsSemisimpleModule R (Head R) :=
  (IsArtinian.isSemisimpleModule_iff_jacobson R _).mpr (Module.jacobson_quotient_jacobson ..)

theorem head_contains (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ U : Submodule R (Head R), Nonempty (M ≃ₗ[R] U) := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let f := LinearMap.toSpanSingleton R M x
  let q := (Module.jacobson R R).liftQ f (IsSemisimpleModule.jacobson_le_ker R R R M f)
  apply LinearMap.linearEquiv_of_ne_zero (f := q)
  intro h
  have hx' := LinearMap.congr_fun h ((Module.jacobson R R).mkQ 1)
  change (1 : R) • x = (0 : M) at hx'
  exact hx (by simpa using hx')

end Head

/-- A simple occurs in the head of the regular module. Its isotypic
component there determines its class, and there are only finitely many. -/
instance simpleClassFinite [Finite G] : Finite (SimpleClass k G) := by
  have := IsArtinianRing.of_finite k k[G]
  have := IsNoetherianRing.of_finite k k[G]
  let H := Head k[G]
  let f (X : SimpleClass k G) := isotypicComponent k[G] H X.out.ρ.asModule
  have hf (X : SimpleClass k G) : f X ∈ isotypicComponents k[G] H := by
    obtain ⟨U,⟨e⟩⟩ := head_contains k[G] X.out.ρ.asModule
    exact ⟨U, IsSimpleModule.congr e.symm, e.isotypicComponent_eq⟩
  refine Finite.of_injective (fun X => (⟨f X,hf X⟩ : isotypicComponents k[G] H)) ?_
  intro X Y h
  obtain ⟨U,⟨e⟩⟩ := head_contains k[G] X.out.ρ.asModule
  have := IsSimpleModule.congr e.symm
  have hu : U ≤ f Y := by
    rw [← show f X = f Y from congrArg Subtype.val h]
    exact le_sSup ⟨e.symm⟩
  obtain ⟨g⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent k[G] H Y.out.ρ.asModule) _ hu
  have eq := Irrep.cls_eq_of_linearEquiv (S := X.out) (T := Y.out) (e.trans g)
  exact (Quotient.out_eq X).symm.trans (eq.trans (Quotient.out_eq Y))

instance projectiveClassesFinite [Finite G] : Finite (ProjectiveClasses k G) :=
  inferInstanceAs (Finite {c : SimpleClass k G // c ∈ ProjectiveClasses k G})

end AWC
