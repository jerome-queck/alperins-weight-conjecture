module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The numerical Alperin weight conjecture

A weight over an algebraically closed field of characteristic p is a p-subgroup
Q together with a simple projective module for N(Q)/Q up to isomorphism.
For each conjugacy class of Q it suffices to count these local module classes:
the stabilizer acts by inner automorphisms on the quotient. We clear |G| in
the orbit sum, assigning each actual Q multiplicity |N(Q)|.
-/

@[expose] public section

noncomputable section

namespace AWC

open scoped MonoidAlgebra
open Subgroup

universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]

/-- Irreducible representations. Finite dimensionality follows for a finite group. -/
structure Irrep (k G : Type u) [Field k] [Group G] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module k V]
  ρ : Representation k G V
  [irr : Representation.IsIrreducible ρ]

attribute [instance] Irrep.add Irrep.mod Irrep.irr

namespace Irrep

instance (S : Irrep k G) : Nontrivial S.V :=
  letI := IsSimpleModule.nontrivial k[G] S.ρ.asModule
  S.ρ.asModuleEquiv.injective.nontrivial


instance [Finite G] (S : Irrep k G) : FiniteDimensional k S.V :=
  Module.Finite.of_surjective S.ρ.asModuleEquiv.toLinearMap S.ρ.asModuleEquiv.surjective

/-- The equivalence relation forgets the choice of underlying vector space. -/
def iso (k G : Type u) [Field k] [Group G] : Setoid (Irrep k G) where
  r S T := Nonempty (S.ρ.Equiv T.ρ)
  iseqv := ⟨fun S => ⟨.refl S.ρ⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Higman's criterion, with no division by the group order. -/
def HasTraceOne [Finite G] (S : Irrep k G) : Prop :=
  letI := Fintype.ofFinite G
  ∃ t : Module.End k S.V, ∀ v : S.V, ∑ g : G, S.ρ g (t (S.ρ g⁻¹ v)) = v

end Irrep

/-- Isomorphism classes of simple kG-modules. -/
abbrev SimpleClass (k G : Type u) [Field k] [Group G] := Quotient (Irrep.iso k G)

def Irrep.cls (S : Irrep k G) : SimpleClass k G := Quotient.mk _ S

theorem Irrep.cls_eq_iff (S T : Irrep k G) :
    S.cls = T.cls ↔ Nonempty (S.ρ.Equiv T.ρ) := Quotient.eq

/-- Isomorphism classes with a projective representative. -/
def ProjectiveClasses (k G : Type u) [Field k] [Group G] [Finite G] : Set (SimpleClass k G) :=
  {c | ∃ S : Irrep k G, S.cls = c ∧ Module.Projective k[G] S.ρ.asModule}

/-- The local group of a subgroup. -/
abbrev Local (Q : Subgroup G) := (normalizer Q : Subgroup G) ⧸ Q.subgroupOf (normalizer Q)

def l (k G : Type u) [Field k] [Group G] := Nat.card (SimpleClass k G)

def z (k G : Type u) [Field k] [Group G] [Finite G] := Nat.card (ProjectiveClasses k G)

/-- All p-subgroups, including the trivial one. -/
abbrev PSub (p : ℕ) (G : Type u) [Group G] := {Q : Subgroup G // IsPGroup p Q}

/-- |G| times the number of conjugacy classes of weights. -/
def mass (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] : ℕ :=
  letI := Fintype.ofFinite (PSub p G)
  ∑ Q : PSub p G, Nat.card (normalizer (Q.val : Set G)) * z k (Local Q.val)

/-- The numerical weight equality for one group over one field. -/
def Holds (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] : Prop :=
  Nat.card G * l k G = mass p k G

/-- The global, block-free conjecture. -/
def AlperinWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G], Holds p k G

end AWC
