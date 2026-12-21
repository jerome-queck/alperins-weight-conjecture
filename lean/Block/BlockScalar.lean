-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Statement
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Induction

/-! # Central characters of simples and their normalizer quotients -/

@[expose] public section
noncomputable section
namespace AWC.Block
open MonoidAlgebra Subgroup
open scoped MonoidAlgebra
universe u

variable {k G : Type u} [Field k] [Group G] {E a : k[G]}

abbrev Center (k G : Type u) [Field k] [Group G] := Subalgebra.center k k[G]

theorem central_val (z : Center k G) : Central z.val :=
  fun b => (Subalgebra.mem_center_iff.mp z.property b).symm

def inCenter (h : Central a) : Center k G :=
  ⟨a, Subalgebra.mem_center_iff.mpr (fun b => (h b).symm)⟩

/-- The elementary test in the group ring is primitivity in its centre. -/
theorem isBlock_iff (b : Center k G) : IsBlock b.val ↔ TauCeti.IsBlockIdempotent b := by
  rw [TauCeti.IsBlockIdempotent, TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
  constructor
  · intro h
    refine ⟨Subtype.ext h.idempotent.eq, fun e => h.nonzero (congrArg Subtype.val e),
      fun f hf _ hfe => ?_⟩
    exact (h.primitive f.val (central_val f) (congrArg Subtype.val hf.eq)
      (congrArg Subtype.val hfe)).imp Subtype.ext Subtype.ext
  · rintro ⟨h, hn, he⟩
    refine ⟨central_val b, congrArg Subtype.val h.eq, fun e => hn (Subtype.ext e),
      fun F hc hi hfe => ?_⟩
    have t : inCenter hc * b = inCenter hc := Subtype.ext hfe
    exact (he _ (Subtype.ext hi.eq) ((mul_comm _ _).trans t) t).imp
      (congrArg Subtype.val) (congrArg Subtype.val)

variable [Finite G] {X : SimpleClass k G}

theorem IsBlock.simple [IsAlgClosed k] (h : IsBlock E) :
    ∃ X : SimpleClass k G, Selected E X := by
  by_contra! he
  obtain ⟨n,hn⟩ := radical_nilpotence k G
  exact h.nonzero (h.idempotent.eq_zero_of_isNilpotent ⟨n,hn E
    (fun X => (selected_or_zero h.central h.idempotent X).resolve_left (he X))⟩)

variable {p : ℕ} [Fact p.Prime] [CharP k p] {Q : Subgroup G}

theorem atSubgroup_mul (hq : IsPGroup p Q) (ha : Central a) (he : Central E) :
    atSubgroup Q (a*E) = atSubgroup Q a * atSubgroup Q E := by
  rw [atSubgroup_eq hq (ha.mul he),atSubgroup_eq hq ha,atSubgroup_eq hq he,
    mark_mul hq (centralizer_le_normalizer _) ha he,map_mul]

/-- Restriction followed by passage to the quotient acts as an algebra map on centres. -/
def atCenter (hq : IsPGroup p Q) : Center k G →ₐ[k] Center k (Local Q) where
  toFun z := inCenter (atSubgroup_central hq (central_val z))
  map_one' := Subtype.ext (atSubgroup_one Q)
  map_mul' z w := Subtype.ext (atSubgroup_mul hq (central_val z) (central_val w))
  map_zero' := Subtype.ext (map_zero (atSubgroup Q))
  map_add' z w := Subtype.ext (map_add (atSubgroup Q) z.val w.val)
  commutes' c := by
    apply Subtype.ext
    change atSubgroup Q (algebraMap k k[G] c) = algebraMap k k[Local Q] c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, atSubgroup_one, Algebra.algebraMap_eq_smul_one]

variable [IsAlgClosed k]

/-- Schur's lemma gives a character of the centre for every simple module. -/
theorem scalarCharacter (X : SimpleClass k G) :
    ∃ φ : Center k G →ₐ[k] k, ∀ z : Center k G, act X z.val = φ z • 1 := by
  let f := Algebra.ofId k (Module.End k (M X))
  let t := (act X).comp (Subalgebra.center k k[G]).val
  have ht (z : Center k G) : t z ∈ f.range := by
    obtain ⟨r, hr⟩ := Ordinary.central_scalar X (central_val z)
    exact ⟨r, (Algebra.algebraMap_eq_smul_one r).trans hr.symm⟩
  let e := AlgEquiv.ofInjective f f.injective
  refine ⟨e.symm.toAlgHom.comp (t.codRestrict _ ht), fun z => ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  exact congrArg Subtype.val (e.apply_symm_apply (t.codRestrict _ ht z)).symm

omit [Finite G] [IsAlgClosed k] in
theorem selected_iff_scalar {φ : Center k G →ₐ[k] k}
    (hφ : ∀ z : Center k G, act X z.val = φ z • 1) (z : Center k G) :
    Selected z.val X ↔ φ z = 1 := by
  rw [Selected, hφ]
  exact ⟨fun h => smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
    (h.trans (one_smul k _).symm), fun h => by rw [h, one_smul]⟩

theorem IsBlock.local_scalar (h : IsBlock E) (hx : Selected E X)
    (hq : IsPGroup p Q) {Y : SimpleClass k (Local Q)} (hy : Selected (atSubgroup Q E) Y)
    (ha : Central a) {r : k} (hr : act X a = r • 1) : act Y (atSubgroup Q a) = r • 1 := by
  obtain ⟨φ, hφ⟩ := scalarCharacter X
  obtain ⟨ψ, hψ⟩ := scalarCharacter Y
  have hb := (isBlock_iff (inCenter h.central)).mp h
  have eq : φ = ψ.comp (atCenter hq) := hb.algHom_ext
    ((selected_iff_scalar hφ _).mp hx) ((selected_iff_scalar hψ (atCenter hq _)).mp hy)
  exact (hψ (atCenter hq (inCenter ha))).trans
    ((congrArg (fun f : Center k G →ₐ[k] k => f (inCenter ha) • (1 : Module.End k (M Y)))
      eq.symm).trans (by
        have e : φ (inCenter ha) = r :=
          smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
            ((hφ _).symm.trans hr)
        rw [e]))

end AWC.Block
