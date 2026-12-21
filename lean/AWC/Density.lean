-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Finiteness
public import Mathlib.LinearAlgebra.Trace

/-!
# Simultaneous density for the simple representations

Take one representative of every simple class. By Schur's lemma every
endomorphism of their product over k[G] is diagonal scalar. Thus any tuple of
linear operators commutes with all such endomorphisms. Jacobson density then
realizes the tuple by one element of k[G].
-/

@[expose] public section
noncomputable section
namespace AWC

open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G]

/-- One left module in each isomorphism class. -/
abbrev M (X : SimpleClass k G) := X.out.ρ.asModule

instance nontrivialM (X : SimpleClass k G) : Nontrivial (M X) :=
  IsSimpleModule.nontrivial k[G] (M X)

def act (X : SimpleClass k G) : k[G] →ₐ[k] Module.End k (M X) := Algebra.lsmul k k _

@[simp] theorem act_apply (X : SimpleClass k G) (a : k[G]) (x : M X) : act X a x = a • x := rfl

theorem Irrep.moduleEquiv {S T : Irrep k G} (h : S.cls = T.cls) :
    Nonempty (S.ρ.asModule ≃ₗ[k[G]] T.ρ.asModule) := by
  obtain ⟨e⟩ := (Irrep.cls_eq_iff _ _).mp h
  exact ⟨LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap)
    e.toLinearEquiv.bijective⟩

theorem simple_realized (V : Type u) [AddCommGroup V] [Module k[G] V]
    [IsSimpleModule k[G] V] : ∃ X : SimpleClass k G, Nonempty (M X ≃ₗ[k[G]] V) := by
  let _ := RestrictScalars.module k k[G] V
  let S : Irrep k G :=
    { V := RestrictScalars k k[G] V
      mod := RestrictScalars.module k k[G] V
      ρ := Representation.ofModule V
      irr := (Representation.isSimpleModule_iff_irreducible_ofModule V).mp inferInstance }
  let e : (Representation.ofModule (k := k) (G := G) V).asModule ≃ₗ[k[G]] V :=
    { (Representation.ofModule (k := k) (G := G) V).asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv k k[G] V) with
      map_smul' := fun a v => Representation.smul_ofModule_asModule V a v }
  obtain ⟨d⟩ := Irrep.moduleEquiv (S := S.cls.out) (T := S) (Quotient.out_eq S.cls)
  exact ⟨S.cls, ⟨d.trans e⟩⟩

theorem off_diagonal_zero {X Y : SimpleClass k G} (h : X ≠ Y)
    (f : M X →ₗ[k[G]] M Y) : f = 0 := by
  refine f.bijective_or_eq_zero.resolve_left fun hb => h ?_
  have he := Irrep.cls_eq_of_linearEquiv (S := X.out) (T := Y.out) (LinearEquiv.ofBijective f hb)
  exact (Quotient.out_eq X).symm.trans (he.trans (Quotient.out_eq Y))

variable [Finite G]

omit [Finite G] in
/-- The kernel of the joint action is the Jacobson radical. -/
theorem act_zero_iff (a : k[G]) :
    (∀ X : SimpleClass k G, act X a = 0) ↔ a ∈ Ring.jacobson k[G] := by
  constructor
  · intro h
    refine Submodule.mem_sInf.mpr fun I hI => ?_
    have : IsSimpleModule k[G] (k[G] ⧸ I) := isSimpleModule_iff_isCoatom.mpr hI
    obtain ⟨X, ⟨e⟩⟩ := simple_realized (k := k) (G := G) (k[G] ⧸ I)
    obtain ⟨x, hx⟩ := e.surjective (I.mkQ 1)
    have eq : e (a • x) = 0 := by
      rw [← act_apply, h X]; simp
    rw [map_smul, hx, ← map_smul, smul_eq_mul, mul_one] at eq
    exact Submodule.Quotient.mk_eq_zero _ |>.mp eq
  · intro h X
    ext x
    exact Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator k[G] (M X) h) x

theorem radical_nilpotence (k G : Type u) [Field k] [Group G] [Finite G] :
    ∃ n : ℕ, ∀ a : k[G], (∀ X : SimpleClass k G, act X a = 0) → a ^ n = 0 := by
  have := IsArtinianRing.of_finite k k[G]
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := k[G])
  refine ⟨n, fun a ha => ?_⟩
  have h := Ideal.pow_mem_pow ((act_zero_iff a).mp ha) n
  rw [hn] at h
  exact h

variable [IsAlgClosed k]

theorem schur (X : SimpleClass k G) (f : Module.End k[G] (M X)) :
    ∃ c : k, ∀ v, f v = c • v := by
  obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).surjective f
  exact ⟨c, fun _ => rfl⟩

abbrev AllSimples (k G : Type u) [Field k] [Group G] := (X : SimpleClass k G) → M X

theorem diagonal (f : Module.End k[G] (AllSimples k G)) (Y : SimpleClass k G) :
    ∃ c : k, ∀ x : AllSimples k G, f x Y = c • x Y := by
  classical
  let _ := Fintype.ofFinite (SimpleClass k G)
  let d (X : SimpleClass k G) : M X →ₗ[k[G]] M Y :=
    (LinearMap.proj Y).comp (f.comp (LinearMap.single k[G] M X))
  obtain ⟨c, hc⟩ := schur Y (d Y)
  refine ⟨c, fun x => ?_⟩
  calc
    f x Y = f (∑ X, Pi.single X (x X)) Y := by rw [LinearMap.sum_single_apply]
    _ = ∑ X, d X (x X) := by rw [map_sum, Finset.sum_apply]; rfl
    _ = d Y (x Y) := Finset.sum_eq_single_of_mem Y (Finset.mem_univ _) fun X _ hn => by
      rw [off_diagonal_zero hn (d X)]; rfl
    _ = _ := hc _

theorem simultaneous_density (t : (X : SimpleClass k G) → Module.End k (M X)) :
    ∃ a : k[G], ∀ X, act X a = t X := by
  classical
  let E := Module.End k[G] (AllSimples k G)
  have : Module.Finite E (AllSimples k G) :=
    Module.Finite.of_restrictScalars_finite k E _
  let F : Module.End E (AllSimples k G) :=
    { toFun := fun v X => t X (v X)
      map_add' := fun x y => funext fun X => (t X).map_add _ _
      map_smul' := by
        intro e x
        funext Y
        obtain ⟨c, hc⟩ := diagonal e Y
        change t Y (e x Y) = e (fun X => t X (x X)) Y
        rw [hc, hc, map_smul] }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective
    (R := k[G]) (M := AllSimples k G) F
  refine ⟨a, fun X => ?_⟩
  ext x
  have h := congrFun (LinearMap.congr_fun ha (Pi.single X x)) X
  change a • (Pi.single X x : AllSimples k G) X = t X ((Pi.single X x : AllSimples k G) X) at h
  rw [Pi.single_eq_same] at h
  exact h

end AWC
