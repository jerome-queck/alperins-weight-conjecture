-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.TransferScalar
public import TauCeti.RepresentationTheory.CharacterTable.Degree.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import AWC.WeightPairs

/-! # Defect-zero characters and ordinary weights -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary

/-! ## Ordinary degrees, transfer scalars and defect zero -/

section
section
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

def degree (X : SimpleClass k G) := Module.finrank k (M X)
def index (X : SimpleClass k G) := Nat.card G / degree X

theorem degree_pos (X : SimpleClass k G) : 0 < degree X := Module.finrank_pos

variable [IsAlgClosed k] [CharZero k]

omit [Finite G] in
theorem degree_dvd (X : SimpleClass k G) : degree X ∣ Nat.card G := by
  rw [degree,X.out.ρ.asModuleEquiv.finrank_eq]
  exact X.out.ρ.finrank_dvd_card

omit [Finite G] in
theorem index_mul (X : SimpleClass k G) : index X * degree X = Nat.card G :=
  Nat.div_mul_cancel (degree_dvd X)

theorem factor_eq_cast (X : SimpleClass k G) : factor X = (index X : k) := by
  apply mul_right_cancel₀ (show (degree X : k) ≠ 0 from Nat.cast_ne_zero.mpr (degree_pos X).ne')
  rw [← Nat.cast_mul,index_mul]
  exact factor_dim X

/-- Ordinary irreducible classes whose character degree has the full p-part of |G|. -/
abbrev DefectZero (p : ℕ) (F G : Type u) [Field F] [Group G] :=
  {i : SimpleClass F G // ¬ p ∣ index i}

theorem defect_iff (p : ℕ) [hp : Fact p.Prime] (i : SimpleClass k G) :
    ¬p ∣ index i ↔ multiplicity p (degree i) = multiplicity p (Nat.card G) := by
  have hn : index i ≠ 0 := by
    intro h
    have he := index_mul i
    rw [h,zero_mul] at he
    exact Nat.card_pos.ne' he.symm
  rw [← index_mul i,Nat.multiplicity_mul hn (degree_pos i).ne']
  have h : multiplicity p (index i) = 0 ↔ ¬ p ∣ index i := by
    simp [Nat.multiplicity_eq_zero_iff,hp.out.ne_one,hn]
  rw [← h]
  omega

end

/-! ## Realizing the ordinary weights as character functions -/

open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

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

end

/-! ## Ordinary weights modulo simultaneous conjugation -/

open MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]

section
variable {Q R T : PSub p G} {g h : G}

abbrev Pair (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ Q : PSub p G, ZChar p k (Local Q.val)

/-- Transport a character along the isomorphism of normalizer quotients. -/
def pull (e : g • Q = R) (χ : ZChar p k (Local R.val)) : ZChar p k (Local Q.val) := by
  refine ⟨χ.val ∘ Weight.transport e,?_,?_⟩
  · obtain ⟨S,hS⟩ := χ.property.1
    rw [← hS]
    exact ⟨S.inflate (Weight.transport e).toMonoidHom (Weight.transport e).surjective,rfl⟩
  obtain ⟨d,hd,hp⟩ := χ.property.2
  refine ⟨d,?_,?_⟩
  · rw [comp_apply,map_one,hd]
  rw [Nat.card_congr (Weight.transport e).toEquiv,hp]

theorem pull_trans (e : g • Q = R) (f : h • R = T) (χ : ZChar p k (Local T.val)) :
    pull e (pull f χ) = pull (show (h*g) • Q = T by rw [mul_smul,e,f]) χ := by
  apply Subtype.ext
  change (χ.val ∘ Weight.transport f) ∘ Weight.transport e = χ.val ∘ Weight.transport _
  rw [← Weight.transport_trans e f]
  rfl

theorem pull_inner (e : g • Q = Q) (χ : ZChar p k (Local Q.val)) : pull e χ = χ := by
  apply Subtype.ext
  change χ.val ∘ Weight.transport e = χ.val
  obtain ⟨y,hy⟩ := Weight.transport_inner e
  obtain ⟨S,hS⟩ := χ.property.1
  rw [← hS,hy]
  exact funext fun x => Representation.char_conj S.ρ x y

/-- The subgroup is conjugated by g and the character is transported with it. -/
def Conjugate (X Y : Pair p k G) : Prop :=
  ∃ (g : G) (e : g • X.1 = Y.1), pull e Y.2 = X.2

def conjugacy (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Setoid (Pair p k G) where
  r := Conjugate
  iseqv := fibreEquivalence (G := G) (fun Q : PSub p G => ZChar p k (Local Q.val))
    pull pull_inner pull_trans

abbrev Classes (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Quotient (conjugacy p k G)

end

/-! ## Orbit representatives for ordinary weights -/

def orbitEquiv (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Representatives p k G ≃ Classes p k G :=
  orbitRepresentatives (G := G) (fun Q : PSub p G => ZChar p k (Local Q.val))
    (conjugacy p k G) pull pull_inner (fun _ _ => Iff.rfl)

instance [Fact p.Prime] [IsAlgClosed k] [CharZero k] : Finite (Classes p k G) :=
  Finite.of_equiv _ (orbitEquiv p k G)

end AWC.Ordinary
