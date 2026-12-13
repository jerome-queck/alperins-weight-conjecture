module

public import AWC.OrdinaryPairs

/-! # Orbit representatives for ordinary weights -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]

abbrev Representatives (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ o : orbitRel.Quotient G (PSub p G), ZChar p k (Local o.out.val)

def orbitMap (X : Representatives p k G) : Classes p k G :=
  Quotient.mk _ ⟨X.1.out,X.2⟩

theorem orbitMap_bijective : Bijective (orbitMap (p:=p) (k:=k) (G:=G)) := by
  constructor
  · rintro ⟨o,X⟩ ⟨b,Y⟩ h
    have hc : Conjugate (p:=p) (k:=k) (G:=G) ⟨o.out,X⟩ ⟨b.out,Y⟩ := Quotient.exact h
    obtain ⟨g,e,he⟩ := hc
    have ht : b = o := by
      rw [← Quotient.out_eq b,← Quotient.out_eq o]
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g,e⟩))
    subst b
    change pull (show g • o.out = o.out from e) Y = X at he
    rw [pull_inner] at he
    rw [he]
  intro c
  induction c using Quotient.inductionOn with
  | _ P =>
    let o : orbitRel.Quotient G (PSub p G) := Quotient.mk _ P.1
    have h : orbitRel G (PSub p G) P.1 o.out := Quotient.exact (Quotient.out_eq o).symm
    obtain ⟨g,e⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact ⟨⟨o,pull e P.2⟩,Quotient.sound (show Conjugate (p:=p) (k:=k) (G:=G)
      ⟨o.out,pull e P.2⟩ P from ⟨g,e,rfl⟩)⟩

def orbitEquiv (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Representatives p k G ≃ Classes p k G := Equiv.ofBijective orbitMap orbitMap_bijective

instance [Fact p.Prime] [IsAlgClosed k] [CharZero k] : Finite (Classes p k G) :=
  Finite.of_equiv _ (orbitEquiv p k G)

end AWC.Ordinary
