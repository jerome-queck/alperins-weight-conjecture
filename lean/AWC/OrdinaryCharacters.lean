module

public import AWC.DefectCount
public import Mathlib.RepresentationTheory.Character

/-! # Realizing the ordinary weights as character functions -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- An ordinary irreducible character of defect zero, as a function. -/
abbrev ZChar (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  {χ : G → k // (∃ S : Irrep k G, S.ρ.character = χ) ∧
    ∃ d : ℕ, χ 1 = ↑d ∧ multiplicity p d = multiplicity p (Nat.card G)}

def character (X : SimpleClass k G) : G → k := X.out.ρ.character

omit [Finite G] in
theorem character_cls (S : Irrep k G) : character S.cls = S.ρ.character := by
  obtain ⟨e⟩ := (Irrep.cls_eq_iff S.cls.out S).mp (Quotient.out_eq _)
  exact Representation.char_iso e

theorem character_one (X : SimpleClass k G) : character X 1 = ↑(degree X) := by
  rw [character,Representation.char_one,degree,X.out.ρ.asModuleEquiv.finrank_eq]

omit [Finite G] in
theorem trace_character (X : SimpleClass k G) (g : G) :
    traces (of k G g) X = character X g := by
  have h : act X (of k G g) = X.out.ρ.asModuleEquiv.symm.conj (X.out.ρ g) := by
    ext x
    change act X (of k G g) x = X.out.ρ.asModuleEquiv.symm (X.out.ρ g (X.out.ρ.asModuleEquiv x))
    rw [Representation.asModuleEquiv_symm_map_rho,
      LinearEquiv.symm_apply_apply,act_apply]
  rw [traces_apply,h,trace_conj']
  rfl

variable [IsAlgClosed k]

theorem character_injective : Injective (character (G:=G) (k:=k)) := by
  classical
  intro X Y he
  have h : (LinearMap.proj X).comp traces = (LinearMap.proj Y).comp traces := by
    refine group_ext fun g => ?_
    change traces _ X = traces _ Y
    rw [trace_character,trace_character,he]
  obtain ⟨a,ha⟩ := traces_surjective (Pi.single X (1:k))
  have hc : traces a X = traces a Y := LinearMap.congr_fun h a
  by_contra hne
  rw [ha,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hne)] at hc
  exact one_ne_zero hc

variable [CharZero k]

def asCharacter (p : ℕ) [Fact p.Prime] (X : DefectZero p k G) : ZChar p k G :=
  ⟨character X.val,⟨X.val.out,rfl⟩,degree X.val,character_one X.val,
    (defect_iff p X.val).mp X.property⟩

def characterEquiv (p : ℕ) [Fact p.Prime] : DefectZero p k G ≃ ZChar p k G := by
  refine Equiv.ofBijective (asCharacter p) ⟨fun _ _ h =>
    Subtype.ext (character_injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨χ,⟨S,rfl⟩,d,hd,hp⟩
  have he : degree S.cls = d := by
    apply Nat.cast_injective (R:=k)
    rw [← character_one,character_cls,hd]
  refine ⟨⟨S.cls,(defect_iff p S.cls).mpr (he.symm ▸ hp)⟩,Subtype.ext ?_⟩
  exact character_cls S

instance (p : ℕ) [Fact p.Prime] : Finite (ZChar p k G) :=
  Finite.of_equiv _ (characterEquiv p)

end AWC.Ordinary
