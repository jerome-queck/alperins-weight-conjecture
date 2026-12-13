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

theorem head_component (M : Type u) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    isotypicComponent R (Head R) M ∈ isotypicComponents R (Head R) := by
  obtain ⟨U, ⟨e⟩⟩ := head_contains R M
  exact ⟨U, IsSimpleModule.congr e.symm, e.isotypicComponent_eq⟩

theorem equiv_of_component_eq (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N]
    (h : isotypicComponent R (Head R) M = isotypicComponent R (Head R) N) :
    Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨U, ⟨e⟩⟩ := head_contains R M
  have := IsSimpleModule.congr e.symm
  have le : U ≤ isotypicComponent R (Head R) N :=
    h ▸ (show U ≤ isotypicComponent R (Head R) M from le_sSup ⟨e.symm⟩)
  obtain ⟨f⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent R (Head R) N) U le
  exact ⟨e.trans f⟩
end Head

instance simpleClassFinite [Finite G] : Finite (SimpleClass k G) := by
  have := IsArtinianRing.of_finite k k[G]
  have := IsNoetherianRing.of_finite k k[G]
  let f : SimpleClass k G → isotypicComponents k[G] (Head k[G]) :=
    fun x => ⟨_, head_component k[G] x.out.ρ.asModule⟩
  refine Finite.of_injective f ?_
  intro x y h
  obtain ⟨e⟩ := equiv_of_component_eq k[G] x.out.ρ.asModule y.out.ρ.asModule
    (congrArg Subtype.val h)
  have eq := Irrep.cls_eq_of_linearEquiv (S := x.out) (T := y.out) e
  exact (Quotient.out_eq x).symm.trans (eq.trans (Quotient.out_eq y))

instance projectiveClassesFinite [Finite G] : Finite (ProjectiveClasses k G) :=
  inferInstanceAs (Finite {c : SimpleClass k G // c ∈ ProjectiveClasses k G})

end AWC
