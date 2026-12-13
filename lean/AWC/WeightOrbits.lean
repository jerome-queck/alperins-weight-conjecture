module

public import AWC.WeightPairs

/-! # Orbit representatives compute the quotient of actual weights -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
namespace Weight
variable {Q R T : PSub p G} {g h : G}
variable [Finite G]

def orbitMap (X : WeightClass p k G) : Classes p k G :=
  Quotient.mk _ ⟨X.1.out,X.2⟩

theorem orbitMap_injective : Injective (orbitMap (p:=p) (k:=k) (G:=G)) := by
  rintro ⟨o,X⟩ ⟨b,Y⟩ h
  have hc : Conjugate (p:=p) (k:=k) (G:=G) ⟨o.out,X⟩ ⟨b.out,Y⟩ := Quotient.exact h
  obtain ⟨g,e,he⟩ := hc
  have ht : b = o := by
    rw [← Quotient.out_eq b,← Quotient.out_eq o]
    exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g,e⟩))
  subst b
  change pull (show g • o.out = o.out from e) Y = X at he
  rw [pull_inner] at he
  rw [he]

theorem orbitMap_surjective : Surjective (orbitMap (p:=p) (k:=k) (G:=G)) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ P =>
    let o : orbitRel.Quotient G (PSub p G) := Quotient.mk _ P.1
    have h : orbitRel G (PSub p G) P.1 o.out := Quotient.exact (Quotient.out_eq o).symm
    obtain ⟨g,e⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact ⟨⟨o,pull e P.2⟩,Quotient.sound (show Conjugate (p:=p) (k:=k) (G:=G)
      ⟨o.out,pull e P.2⟩ P from ⟨g,e,rfl⟩)⟩

def orbitEquiv (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    WeightClass p k G ≃ Classes p k G :=
  Equiv.ofBijective orbitMap ⟨orbitMap_injective,orbitMap_surjective⟩

instance : Finite (Classes p k G) := Finite.of_equiv _ (orbitEquiv p k G)

end Weight
end AWC
