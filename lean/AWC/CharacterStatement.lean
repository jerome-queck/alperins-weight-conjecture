-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The character statement

A single reduction of the algebraic integers fixes the lifts of roots of
unity and the block test. Each conjugacy class of p-subgroups contributes
one normalizer quotient. For comparison with the simultaneous conjugacy
relation on pairs see Ordinary.orbitEquiv.
-/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction
open scoped Pointwise MonoidAlgebra Classical
universe u

def Central {R G : Type*} [CommRing R] [Group G] (a : R[G]) : Prop :=
  ∀ b : R[G], a * b = b * a

variable {p : ℕ} {G k F : Type u} [Group G] [Field k] [Field F]

/-- Irreducible representations. Finite dimensionality follows for a finite group. -/
structure Irrep (k G : Type u) [Field k] [Group G] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  ρ : Representation k G V
  [irr : Representation.IsIrreducible ρ]

attribute [instance] Irrep.add Irrep.mod Irrep.irr

/-- The local group of a subgroup. -/
abbrev Local (Q : Subgroup G) := (normalizer Q : Subgroup G) ⧸ Q.subgroupOf (normalizer Q)

/-- All p-subgroups, including the trivial one. -/
abbrev PSub (p : ℕ) (G : Type u) [Group G] := {Q : Subgroup G // IsPGroup p Q}

/-- Conjugation action on the p-subgroups. -/
instance : MulAction G (PSub p G) where
  smul g Q := ⟨MulAut.conj g • Q.val, Q.property.map _⟩
  one_smul Q := Subtype.ext (show MulAut.conj (1 : G) • Q.val = Q.val by simp)
  mul_smul g h Q := Subtype.ext
    (show MulAut.conj (g*h) • Q.val = MulAut.conj g • MulAut.conj h • Q.val by
      rw [map_mul, mul_smul])

/-- The largest normal p-subgroup. -/
def pCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  sSup {K : Subgroup G | K.Normal ∧ IsPGroup p K}

/-- An ordinary irreducible character whose degree has the full p-part of the group order. -/
abbrev Ordinary.ZChar (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  {χ : G → k // (∃ S : Irrep k G, S.ρ.character = χ) ∧
    ∃ d : ℕ, χ 1 = ↑d ∧ multiplicity p d = multiplicity p (Nat.card G)}

abbrev Ordinary.Representatives (p : ℕ) (F G : Type u) [Field F] [Group G] [Finite G] :=
  Σ o : orbitRel.Quotient G (PSub p G), Ordinary.ZChar p F (Local o.out.val)

namespace Block

/-- A nonzero primitive idempotent in the centre of the group algebra. -/
structure IsBlock {k G : Type u} [Field k] [Group G] (E : k[G]) : Prop where
  central : Central E
  idempotent : IsIdempotentElem E
  nonzero : E ≠ 0
  primitive : ∀ F : k[G], Central F → IsIdempotentElem F → F * E = F → F = 0 ∨ F = E

namespace Character

abbrev Integers (F : Type*) [Field F] := integralClosure ℤ F

def regularPart (p : ℕ) (G : Type*) := ordCompl[p] (Nat.card G)

variable [Finite G] (σ : Integers F →+* k) (B : k[G])

/-- Values on p-regular elements, given by summing lifted eigenvalues with multiplicity. -/
def BrauerValues (p : ℕ) (σ : Integers F →+* k) (B : k[G]) :
    Set ({g : G // p.Coprime (orderOf g)} → F) :=
  {f | ∃ S : Irrep k G, S.ρ.asAlgebraHom B = 1 ∧ ∀ g,
    ∃ (b : Module.Basis (Fin (Module.finrank k S.V)) k S.V)
      (z : Fin (Module.finrank k S.V) → Integers F),
      (∀ i, (z i : F) ^ regularPart p G = 1 ∧ S.ρ g.val (b i) = σ (z i) • b i) ∧
      f g = ∑ i, (z i : F)}

/-- Sum over C ∩ N(Q), divided by the character degree in characteristic zero. -/
def classRatio (Q : Subgroup G) (χ : Local Q → F) (C : ConjClasses G) : F :=
  let N := normalizer (Q : Set G)
  let _ := Fintype.ofFinite N
  (∑ n : N, if ConjClasses.mk n.val = C then χ (QuotientGroup.mk' (Q.subgroupOf N) n) else 0) / χ 1

/-- The sum of the group elements in a conjugacy class. -/
def classElement (k : Type u) [Field k] (C : ConjClasses G) : k[G] :=
  let _ := Fintype.ofFinite G
  ∑ g : G, if ConjClasses.mk g = C then MonoidAlgebra.of k G g else 0

/-- Test the induced central character on every class sum. -/
def inBlock (Q : Subgroup G) (χ : Local Q → F) : Prop :=
  ∀ S : Irrep k G, S.ρ.asAlgebraHom B = 1 → ∀ C : ConjClasses G,
    ∃ z : Integers F, (z : F) = classRatio Q χ C ∧
      S.ρ.asAlgebraHom (classElement k C) = σ z • 1

/-- One representative of each subgroup orbit. Keep radical Q and those characters in B. -/
def LocalWeights (p : ℕ) (σ : Integers F →+* k) (B : k[G]) : Set (Ordinary.Representatives p F G) :=
  {a | let Q := a.1.out.val
       let N := normalizer (Q : Set G)
       pCore p N = Q.subgroupOf N ∧ inBlock σ B Q a.2.val}

end Character
end Block
end AWC
