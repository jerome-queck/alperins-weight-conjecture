-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Cyclic
public import AWC.Density
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
public import AWC.Classes
public import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.Irreducible

/-! # Counting simple modules by p-regular classes -/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra

/-!
## The joint trace

Simultaneous density lets us realize the trace on each simple independently.
The p-power identity follows by taking a matrix in any basis.

-/

section
open LinearMap
universe u

section End
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

theorem trace_pow_prime {p : ℕ} [Fact p.Prime] [CharP k p] (T : Module.End k V) (s : ℕ) :
    trace k V (T ^ (p^s)) = (trace k V T) ^ (p^s) := by
  let b := Module.finBasis k V
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b]
  change (LinearMap.toMatrixAlgEquiv b _).trace = _
  rw [map_pow, TauCeti.trace_pow_char_pow]
  rfl

end End

variable {k G : Type u} [Field k] [Group G] [Finite G]

def traces : k[G] →ₗ[k] (SimpleClass k G → k) :=
  LinearMap.pi fun X => (trace k (M X)).comp (act X).toLinearMap

omit [Finite G] in
theorem traces_apply (a : k[G]) (X : SimpleClass k G) :
    traces a X = trace k (M X) (act X a) := rfl

omit [Finite G] in
theorem traces_cyclic (a b : k[G]) : traces (a*b) = traces (b*a) := by
  ext X
  rw [traces_apply, traces_apply, map_mul (act X), map_mul (act X), trace_mul_comm]

theorem traces_pow {p : ℕ} [Fact p.Prime] [CharP k p] (a : k[G]) (s : ℕ) :
    traces (a ^ (p^s)) = traces a ^ (p^s) := by
  ext X
  rw [traces_apply, map_pow (act X), trace_pow_prime, Pi.pow_apply, traces_apply]

variable [IsAlgClosed k]

theorem traces_surjective : Function.Surjective (traces (k := k) (G := G)) := by
  intro t
  choose d hd using fun X => trace_surjective (R := k) (M := M X) (t X)
  obtain ⟨a, ha⟩ := simultaneous_density d
  exact ⟨a, funext fun X => by rw [traces_apply, ha, hd]⟩

end

/-!
## Brauer's counting theorem

One representative of every simple class gives a complete, pairwise
inequivalent family. Brauer's theorem in Tau Ceti counts the family.
The trace table on p-regular classes is then a square surjection.

-/

open MonoidAlgebra
universe u
variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [Group G] [Finite G]

def liftRegular (p : ℕ) : (Regular p G → k) →ₗ[k] k[G] :=
  extend (fun c => of k G (rep c.val))

def table (p : ℕ) : (Regular p G → k) →ₗ[k] (SimpleClass k G → k) :=
  traces.comp (liftRegular p)

theorem traces_regular {s : ℕ} (hs : Extracts p G s) (x : G) :
    traces (of k G x) = traces (of k G (x ^ (p^s))) := by
  funext X
  apply iterateFrobenius_inj k p s
  have he (y : G) : traces (of k G y) X ^ (p^s) = traces (of k G (y ^ (p^s))) X := by
    rw [map_pow, traces_pow, Pi.pow_apply]
  rw [iterateFrobenius_def, iterateFrobenius_def, he, he, hs.fixes _ (hs.regular x)]

omit [Finite G] in
theorem regular_iff (c : ConjClasses G) :
    c ∈ TauCeti.pRegularConjClasses p G ↔ ¬ p ∣ orderOf (rep c) := by
  rw [← hp.out.coprime_iff_not_dvd, Nat.coprime_comm,
    ← TauCeti.mk_mem_pRegularConjClasses_iff, mk_rep]

omit [Finite G] in
theorem regular_card :
    Nat.card (Regular p G) = Nat.card (TauCeti.pRegularConjClasses p G) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun c => (regular_iff c).symm)

/-- Brauer’s counting theorem. -/
theorem brauer (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] : l k G = Nat.card (Regular p G) := by
  rw [l, regular_card]
  refine TauCeti.card_eq_card_pRegularConjClasses_of_isIrreducible p
    (fun X : SimpleClass k G => X.out.ρ) ?_ ?_
  · intro X Y h
    exact ⟨fun e => h ((Quotient.out_eq X).symm.trans
      (((Irrep.cls_eq_iff _ _).mpr ⟨e⟩).trans (Quotient.out_eq Y)))⟩
  · intro W _ _ _ σ h
    let S : Irrep k G := { V := W, ρ := σ, irr := h }
    exact ⟨S.cls, (S.cls_eq_iff S.cls.out).mp (Quotient.out_eq S.cls).symm⟩

theorem table_basis {s : ℕ} (hs : Extracts p G s) (x : G) :
    table (k:=k) p (basisVec k (regularMk _ (hs.regular x))) = traces (of k G x) := by
  rw [table, LinearMap.comp_apply, liftRegular, extend_basisVec, traces_regular hs x]
  exact congr_of_cyclic traces traces_cyclic (mk_rep _)

variable [IsAlgClosed k]

theorem table_surjective : Function.Surjective (table (k := k) (G := G) p) := by
  intro t
  obtain ⟨a, rfl⟩ := traces_surjective t
  obtain ⟨s, _, hs⟩ := exists_extracts p G 0
  change traces a ∈ LinearMap.range (table p)
  induction a using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | of x =>
    let i := regularMk _ (hs.regular x)
    exact ⟨basisVec k i, table_basis hs x⟩

def classCoord (C : ConjClasses G) : k[G] →ₗ[k] k :=
  (LinearMap.proj C).comp classes

omit [IsAlgClosed k] in
theorem classCoord_cyclic (C : ConjClasses G) (a b : k[G]) :
    classCoord C (a*b) = classCoord C (b*a) := congrFun (classes_cyclic a b) C

theorem table_injective : Function.Injective (table (k := k) (G := G) p) := by
  let _ := Fintype.ofFinite (Regular p G)
  let _ := Fintype.ofFinite (SimpleClass k G)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr table_surjective
  rw [Module.finrank_pi, Module.finrank_pi, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ← brauer p k G]
  rfl

def traceEquiv (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Regular p G → k) ≃ₗ[k] (SimpleClass k G → k) :=
  LinearEquiv.ofBijective (table p) ⟨table_injective, table_surjective⟩

end AWC
