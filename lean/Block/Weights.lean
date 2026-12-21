-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Local

/-! # Blockwise counts under quotient by a normal p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

section
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H] [Finite G] [Finite H]

def term (E : k[G]) (Q : Subgroup G) : ℕ :=
  Nat.card (N Q) * projCount (atSubgroup Q E)

def mass (p : ℕ) (E : k[G]) : ℕ :=
  letI := Fintype.ofFinite (PSub p G)
  ∑ Q : PSub p G, term E Q.val

def Holds (p : ℕ) (E : k[G]) : Prop := Nat.card G * simpleCount E = mass p E

theorem term_bot (E : k[G]) : term E ⊥ = Nat.card G * projCount E := by
  rw [term,projCount_push localBotEquiv,atSubgroup_bot,N,normalizer_eq_top,card_top]

variable [Fact p.Prime] [CharP k p]

theorem mass_of_pKernel (f : G →* H) (hf : Surjective f) (hker : IsPGroup p f.ker) (E : k[G]) :
    mass p E = Nat.card f.ker * mass p (push f E) := by
  let e : PSub p H → PSub p G := fun Q =>
    ⟨Q.val.comap f, Q.property.comap_of_ker_isPGroup f hker⟩
  have hinj : Injective e := fun _ _ h =>
    Subtype.ext (comap_injective hf (congrArg Subtype.val h))
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (PSub p H)
  unfold mass
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective e hinj
  · intro Q hQ
    have hn : ¬ f.ker ≤ Q.val := fun h => hQ
      ⟨⟨Q.val.map f, Q.property.map f⟩, Subtype.ext (comap_map_eq_self h)⟩
    rw [term,projCount_zero _ (local_z_zero k Q.property hker hn),mul_zero]
  · intro Q
    dsimp only [e,term,N]
    rw [card_normalizer_preimage f hf, projCount_push (localComapEquiv f hf _),
      atSubgroup_push,Nat.mul_assoc]

theorem holds_iff_of_pKernel (f : G →* H) (hf : Surjective f)
    (hker : IsPGroup p f.ker) (E : k[G]) : Holds p E ↔ Holds p (push f E) := by
  rw [Holds,Holds,mass_of_pKernel f hf hker,card_source f hf,simpleCount_push f hf hker,
    Nat.mul_assoc,Nat.mul_right_inj (Nat.card_pos (α := f.ker)).ne']

theorem holds_of_coprime (hp : ¬ p ∣ Nat.card G) (E : k[G]) : Holds p E := by
  let Q₀ : PSub p G := ⟨⊥,IsPGroup.of_bot⟩
  let _ := Fintype.ofFinite (PSub p G)
  unfold Holds mass
  rw [Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ _)]
  · change _ = term E ⊥
    rw [term_bot,projCount_eq_of_all]
    have : NeZero (Nat.card G : k) := ⟨fun h => hp ((CharP.cast_eq_zero_iff k p _).mp h)⟩
    intro X
    induction X using Quotient.inductionOn with
    | _ S => exact ⟨S,rfl,Module.projective_of_isSemisimpleRing ..⟩
  · exact fun Q _ hn => (hn (Subtype.ext (only_bot_of_coprime hp Q))).elim

theorem holds_of_normal_sylow (P : Sylow p G) [P.Normal] (E : k[G]) : Holds p E := by
  let f := QuotientGroup.mk' (P : Subgroup G)
  have hk : IsPGroup p f.ker := by
    dsimp only [f]
    rw [QuotientGroup.ker_mk']
    exact P.isPGroup
  rw [holds_iff_of_pKernel f (QuotientGroup.mk'_surjective _) hk]
  apply holds_of_coprime
  rw [← Subgroup.index_eq_card]
  exact P.not_dvd_index

end

/-! ## Weights selected by a central element -/

open MulAction
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}
    {Q R : PSub p G} {g : G}

omit [Finite G] in
theorem push_conj (he : Central E) (g : G) : push (MulAut.conj g).toMonoidHom E = E := by
  exact push_coeff (MulAut.conj g) _ _ fun x =>
    he.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩))

omit [Finite G] in
theorem transport_element (he : Central E) (e : g • Q = R) :
    push (Weight.transport e).toMonoidHom (atSubgroup Q.val E) = atSubgroup R.val E := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Surjective f := (MulAut.conj g).surjective
  have aux (A : Subgroup G) (h : A = R.val.comap f) :
      push (h.symm ▸ localComapEquiv f hf R.val : Local A ≃* Local R.val).toMonoidHom
        (atSubgroup A E) = atSubgroup R.val E := by
    subst A
    rw [atSubgroup_push]
    exact congrArg _ (push_conj he g)
  exact aux Q.val (Weight.comap_conj e)

def belongs (E : k[G]) (X : Weight.Pair p k G) : Prop :=
  Selected (atSubgroup X.1.val E) X.2.val

theorem belongs_iff (he : Central E) {X Y : Weight.Pair p k G}
    (h : Weight.Conjugate X Y) : belongs E X ↔ belongs E Y := by
  obtain ⟨g,e,heq⟩ := h
  unfold belongs
  rw [← heq]
  exact (selected_inflate (Weight.transport e).toMonoidHom (Weight.transport e).surjective
    (atSubgroup X.1.val E) Y.2.val).trans (by rw [transport_element he e])

def weightSelected (he : Central E) : Weight.Classes p k G → Prop :=
  Quotient.lift (belongs E) (fun _ _ h => propext (belongs_iff he h))

abbrev WeightClasses (p : ℕ) {k G : Type u} [Field k] [Group G] [Finite G]
    {E : k[G]} (he : Central E) := {X : Weight.Classes p k G // weightSelected he X}

abbrev Representatives (p : ℕ) {k G : Type u} [Field k] [Group G] [Finite G] (E : k[G]) :=
  Σ o : orbitRel.Quotient G (PSub p G),
    {X : ProjectiveClasses k (Local o.out.val) // Selected (atSubgroup o.out.val E) X.val}

def weightEquiv (he : Central E) : Representatives p E ≃ WeightClasses p he := by
  let P (X : WeightClass p k G) := Selected (atSubgroup X.1.out.val E) X.2.val
  let e : Representatives p E ≃ {X : WeightClass p k G // P X} :=
    ⟨fun X => ⟨⟨X.1,X.2.val⟩,X.2.property⟩, fun X => ⟨X.val.1,⟨X.val.2,X.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact e.trans ((Weight.orbitEquiv p k G).subtypeEquiv (fun _ => Iff.rfl))

theorem term_smul (he : Central E) (Q : PSub p G) (g : G) :
    term E (g • Q).val = term E Q.val := by
  apply congrArg₂ Nat.mul
  · rw [N,val_smul,← map_equiv_normalizer_eq,card_map_of_injective (MulAut.conj g).injective]
  · symm
    rw [projCount_push (Weight.transport (show g • Q = g • Q from rfl)),transport_element he]

theorem mass_eq_card (p : ℕ) (he : Central E) :
    mass p E = Nat.card G * Nat.card (WeightClasses p he) := by
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (orbitRel.Quotient G (PSub p G))
  rw [← Nat.card_congr (weightEquiv he)]
  unfold mass Representatives
  rw [Nat.card_sigma,Finset.mul_sum,orbit_sum (G := G) _ (term_smul he)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : Nat.card (orbit G o.out) * Nat.card (N o.out.val) = Nat.card G := by
    rw [N,← stabilizer_eq,Nat.card_congr (orbitEquivQuotientStabilizer G o.out)]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  rw [term,← Nat.mul_assoc,h]
  rfl

theorem holds_iff_card (p : ℕ) (he : Central E) :
    Holds p E ↔ simpleCount E = Nat.card (WeightClasses p he) := by
  rw [Holds,mass_eq_card p he,Nat.mul_right_inj (Nat.card_pos (α := G)).ne']

theorem holds_iff_bijection (p : ℕ) (he : Central E) :
    Holds p E ↔ Nonempty ({X : SimpleClass k G // Selected E X} ≃ WeightClasses p he) := by
  rw [holds_iff_card p he,simpleCount,Finite.card_eq]

end AWC.Block

/-! ## The identity selects every simple and every weight -/

namespace AWC
open Subgroup
open scoped MonoidAlgebra

variable (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G]

def Block.weights_one : Block.WeightClasses p (central_one (R := k) (G := G)) ≃
    Weight.Classes p k G := by
  apply Equiv.subtypeUnivEquiv
  intro c
  induction c using Quotient.inductionOn with
  | _ W =>
    change act W.2.val (Block.atSubgroup W.1.val 1) = 1
    rw [Block.atSubgroup_one, map_one]

omit [Finite G] in
theorem Block.simpleCount_one : Block.simpleCount (1 : k[G]) = Nat.card (SimpleClass k G) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun X : SimpleClass k G => map_one (act X))

theorem Block.mass_one :
    Block.mass p (1 : k[G]) = AWC.mass p k G := by
  let _ := Fintype.ofFinite (PSub p G)
  unfold Block.mass AWC.mass
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Block.term, Block.atSubgroup_one]
  exact congrArg (Nat.card (normalizer (Q.val : Set G)) * ·) (Nat.card_congr
    (Equiv.subtypeUnivEquiv fun X : ProjectiveClasses k (Local Q.val) => map_one (act X.val)))

theorem Block.holds_one :
    Block.Holds p (1 : k[G]) ↔ AWC.Holds p k G := by
  rw [Block.Holds, Block.simpleCount_one, Block.mass_one, AWC.Holds]
  rfl

theorem holds_iff_card : Holds p k G ↔ Nat.card (SimpleClass k G) = Nat.card (WeightClass p k G) := by
  rw [← Block.holds_one, Block.holds_iff_card p central_one, Block.simpleCount_one,
    Nat.card_congr (Block.weights_one p k G), Nat.card_congr (Weight.orbitEquiv p k G)]

theorem holds_iff_bijection : Holds p k G ↔ Nonempty (SimpleClass k G ≃ WeightClass p k G) := by
  rw [holds_iff_card, Finite.card_eq]

end AWC
