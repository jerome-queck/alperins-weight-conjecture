import MRRTheorem
import Block.BrauerFunctions
import TauCeti.RepresentationTheory.BrauerCharacter.Recognition

noncomputable section
namespace AWC.Cyclic.Over
open Subgroup Function Block Block.Character Ordinary Representation
open scoped Classical MonoidAlgebra
universe u
variable {G H A k F : Type u} [Group G] [Group H] [Group A] [Field k] [Field F]
  [CharZero F] [IsAlgClosed k] [IsAlgClosed F] [Finite G] [Finite H]
  {p : ℕ} [Fact p.Prime] [CharP k p] {m : ℕ} [NeZero m] [NeZero (m : k)]

abbrev Values (p : ℕ) (F G : Type u) [Group G] := {g : G // p.Coprime (orderOf g)} → F
def value (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m F) (X : SimpleClass k G) :
    Values p F G := fun g => X.out.ρ.brauerCharacter p τ g.val

def restrictValue (p : ℕ) (f : G →* H) (χ : Values p F H) : Values p F G :=
  fun g => χ ⟨f g.val,g.property.of_dvd_right (orderOf_map_dvd f g.val)⟩

variable (e : Over G H A) (τ : rootsOfUnity m k ≃* rootsOfUnity m F)

def characterExtensions (p : ℕ) [Fact p.Prime] [CharP k p]
    (S : Set (Values p F G)) : Set (Values p F H) :=
  {χ | (∃ Y : SimpleClass k H, value p τ Y = χ) ∧ restrictValue p e.inc χ ∈ S}

def enough (p m : ℕ) (G : Type u) [Group G] := ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m

omit [Finite G] [Finite H] [Fact p.Prime] [NeZero m] in
theorem enough_sub (f : G →* H) (hf : Injective f) (h : enough p m H) : enough p m G := by
  intro g hg
  rw [← orderOf_injective f hf]
  exact h _ (hg.of_dvd_right (orderOf_map_dvd f g))

omit [IsAlgClosed F] in
theorem extension_iff (hd : enough p m G) (X : SimpleClass k G) (Y : SimpleClass k H) :
    e.Extends X Y ↔ value p τ X = restrictValue p e.inc (value p τ Y) := by
  have hn : e.inc.range.Normal := e.exact ▸ inferInstance
  let : Representation.IsSemisimpleRepresentation (Y.out.ρ.comp e.inc) :=
    Representation.isSemisimpleRepresentation_comp_of_normal_range Y.out.ρ e.inc
  constructor
  · rintro ⟨i⟩
    funext g
    exact (congrFun (i.brauerCharacter_eq p τ) g.val).trans
      (brauerCharacter_comp p τ Y.out.ρ e.inc g.property)
  · intro h
    apply nonempty_equiv_of_brauerCharacter_eq_of_isSemisimpleRepresentation p τ hd
    funext g
    by_cases hg : p.Coprime (orderOf g)
    · rw [brauerCharacter_comp p τ _ _ hg]
      exact congrFun h ⟨g,hg⟩
    rw [brauerCharacter_of_not_coprime p τ _ hg,brauerCharacter_of_not_coprime p τ _ hg]

omit [IsAlgClosed F] in
theorem character_count (hd : enough p m H) (P : SimpleClass k G → Prop) :
    Nat.card (e.characterExtensions τ p (value p τ '' {x | P x})) = Nat.card (e.EBr P) := by
  have inj : Injective (value (G := H) p τ) :=
    (TauCeti.linearIndependent_brauerCharacter p hd τ
      (fun X : SimpleClass k H => X.out.ρ) (fun X Y hxy => ⟨fun i => hxy ((Quotient.out_eq X).symm.trans
        (((Irrep.cls_eq_iff X.out Y.out).mpr ⟨i⟩).trans (Quotient.out_eq Y)))⟩)).injective
  have he : e.characterExtensions τ p (value p τ '' {x | P x}) =
      value p τ '' {Y : SimpleClass k H | ∃ X, P X ∧ e.Extends X Y} := by
    ext χ
    constructor
    · rintro ⟨⟨Y,rfl⟩,X,hx,ht⟩
      exact ⟨Y,⟨X,hx,(e.extension_iff τ (enough_sub e.inc e.inj hd) X Y).mpr ht⟩,rfl⟩
    · rintro ⟨Y,⟨X,hx,ht⟩,rfl⟩
      exact ⟨⟨Y,rfl⟩,X,hx,(e.extension_iff τ (enough_sub e.inc e.inj hd) X Y).mp ht⟩
  rw [he,Nat.card_image_of_injective inj]
  rfl
end AWC.Cyclic.Over

namespace AWC.Cyclic.Over
open Subgroup Function Block Block.Character Ordinary Representation
open scoped Classical MonoidAlgebra
universe v
variable {G H A k F : Type v} [Group G] [Group H] [Group A] [Field k] [Field F]
  [CharZero F] [IsAlgClosed k] [IsAlgClosed F] [Finite G] [Finite H]
  {p : ℕ} [hp : Fact p.Prime] [CharP k p] {m : ℕ} [NeZero m] [NeZero (m : k)]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m F) (σ : Integers F →+* k)
  {b : k[G]}

/-- Quotient Brauer character in a defect-zero block. The ordinary witness
has full p-part of its degree and the same reduced central character. -/
def defectValues (p : ℕ) [Fact p.Prime] [CharP k p] (G : Type v) [Group G] [Finite G] :
    Set (Values p F G) :=
  {φ | ∃ X : SimpleClass k G, ∃ χ : ZChar p F G,
    Matches σ X (ordinaryClass χ) ∧ value p τ X = φ}

/-- Intersect the characters of the inducing blocks with inflations of the
defect-zero quotient characters. On the index set Q is the p-core. -/
def localValues (hc : Central b) (Q : PSub p G) : Set (Values p F (N Q.val)) :=
  (value p τ '' {X | BQ hc Q X}) ∩
    (restrictValue p (π Q.val) '' defectValues τ σ p (Local Q.val))

omit [IsAlgClosed F] [IsAlgClosed k] [NeZero (m : k)] [CharZero F] [CharP k p] [Fact p.Prime] in
theorem infl_value (Q : Subgroup G) (S : SimpleClass k (Local Q)) :
    value p τ (infl Q S) = restrictValue p (π Q) (value p τ S) := by
  let T := S.out.inflate (π Q) (QuotientGroup.mk'_surjective _)
  have he : (infl Q S).out.cls = T.cls := by
    refine (Quotient.out_eq (infl Q S)).trans ?_
    exact congrArg (infl Q) (Quotient.out_eq S).symm
  obtain ⟨i⟩ := (Irrep.cls_eq_iff _ _).mp he
  funext g
  exact (congrFun (i.brauerCharacter_eq p τ) g.val).trans
    (brauerCharacter_comp p τ S.out.ρ (π Q) g.property)

omit [NeZero (m : k)] in
theorem local_values_eq (hc : Central b) (Q : PSub p G) (hd : enough p m (N Q.val)) :
    localValues τ σ hc Q = value p τ '' {X | dz hc Q X} := by
  have inj : Injective (value (G := N Q.val) p τ) :=
    (TauCeti.linearIndependent_brauerCharacter p hd τ
      (fun X : SimpleClass k (N Q.val) => X.out.ρ) (fun X Y hxy => ⟨fun i => hxy ((Quotient.out_eq X).symm.trans
        (((Irrep.cls_eq_iff X.out Y.out).mpr ⟨i⟩).trans (Quotient.out_eq Y)))⟩)).injective
  ext φ
  constructor
  · rintro ⟨⟨X,hx,rfl⟩,⟨_,⟨S,χ,hs,rfl⟩,he⟩⟩
    have ht : S ∈ ProjectiveClasses k (Local Q.val) :=
      (hs.defect (p := p)).mpr ((characterEquiv p).symm χ).property
    exact ⟨X,⟨hx,⟨⟨S,ht⟩,inj ((infl_value τ Q.val S).trans he)⟩⟩,rfl⟩
  · rintro ⟨_,⟨hx,S,rfl⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,_,⟨S.val,correspondence p σ S,(matches_iff σ S _).mpr rfl,rfl⟩,
      (infl_value τ Q.val S.val).symm⟩

variable [Finite A] [IsCyclic A]
local instance : NeZero (regularPart p H) := ⟨(Nat.ordCompl_pos p Nat.card_pos.ne').ne'⟩
local instance : NeZero (regularPart p H : k) :=
  ⟨(CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_ordCompl hp.out Nat.card_pos.ne')⟩

/-- Conjecture 7.3 for cyclic p'-quotient, as an equality of counts of
Brauer character functions with pointwise restriction. -/
theorem conjecture73_characters (e : Over G H A) (sur : Surjective e.proj)
    (h : ¬ p ∣ Nat.card A) (hb : IsBlock b) :
    let t := liftRoots σ (regularPart p H)
    Nat.card (e.characterExtensions t p (value p t '' {x | Selected b x})) =
      total (fun o : e.Index p => Nat.card ((e.normalOver o.val.out.val).characterExtensions t p
        (localValues t σ hb.central o.val.out))) := by
  let t := liftRoots σ (regularPart p H)
  have hd : enough p (regularPart p H) H := regular_dvd p
  dsimp only
  rw [e.character_count _ hd,e.conjecture73 h sur hb]
  refine total_congr (Equiv.refl _) _ _ fun o => ?_
  let Q := o.val.out
  let L := N (Q.val.map e.inc)
  have hl := enough_sub L.subtype L.subtype_injective hd
  have hn := enough_sub (e.normalOver Q.val).inc (e.normalOver Q.val).inj hl
  change _ = Nat.card ((e.normalOver Q.val).characterExtensions t p (localValues t σ hb.central Q))
  rw [local_values_eq t σ hb.central Q hn,(e.normalOver Q.val).character_count t hl]
end AWC.Cyclic.Over
#print axioms AWC.Cyclic.Over.conjecture73_characters
