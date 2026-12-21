-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Correspondence
public import Block.Statement
public import Block.BlockScalar

/-! # Inflation preserves reduction of central characters -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u

section
section
variable {F k G H : Type u} [Field F] [CharZero F] [Field k] [Group G] [Group H]
    {σ : Integers F →+* k} {Y : SimpleClass k H} {X : SimpleClass F H}

theorem scalar_inflate (f : G →* H) (hf : Surjective f) (a : k[G]) (Y : SimpleClass k H) (v : k) :
    act (inflate f hf Y) a = v • 1 ↔ act Y (push f a) = v • 1 := by
  have he := selected_inflate f hf (a - v • 1 + 1) Y
  rw [map_add,map_sub,map_smul,map_one,Selected,Selected] at he
  rw [map_add,map_sub,map_smul,map_one,add_eq_right,sub_eq_zero] at he
  rw [map_add,map_sub,map_smul,map_one,add_eq_right,sub_eq_zero] at he
  exact he

theorem push_cast (f : G →* H) (a : ℤ[G]) :
    push f (fromInt k a) = fromInt k (mapDomainRingHom ℤ f a) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (Int.castRingHom k) f).symm a

theorem Matches.inflate (m : Matches σ Y X) (f : G →* H) (hf : Surjective f) :
    Matches σ (AWC.inflate f hf Y) (AWC.inflate f hf X) := by
  intro a ha r e
  have hc : Central (mapDomainRingHom ℤ f a) := by
    have h := push_central f hf (map_central (Int.castRingHom F) ha)
    rw [show mapRingHom G (Int.castRingHom F) a = fromInt F a from rfl,push_cast] at h
    intro z
    apply map_injective (Int.castRingHom F) Int.cast_injective
    rw [map_mul,map_mul]
    exact h _
  rw [scalar_inflate,push_cast] at e ⊢
  exact m _ hc r e

theorem character_inflate (f : G →* H) (hf : Surjective f) (X : SimpleClass k H) :
    character (inflate f hf X) = character X ∘ f := by
  induction X using Quotient.inductionOn with
  | _ S =>
    change character (S.inflate f hf).cls = character S.cls ∘ f
    rw [character_cls,character_cls]
    rfl

end

/-! ## Ordinary weights by block -/

variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]
variable {E : k[G]} {σ : Integers F →+* k}
    {Q R : PSub p G} {g : G}

/-- Brauer induction by the reduced central character of the inflated ordinary
representation. The input to the character is the coefficient restriction of E. -/
def Assigned (σ : Integers F →+* k) (E : k[G]) (X : Ordinary.Pair p F G) : Prop :=
  residue σ (inflate (π X.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass X.2))
    (cut (N X.1.val) E) = 1

omit [CharP k p] [IsAlgClosed k] in
theorem assignment_iff (he : Central E) {χ : ZChar p F (Local Q.val)}
    {Y : ProjectiveClasses k (Local Q.val)} (m : Matches σ Y.val (ordinaryClass χ)) :
    Assigned σ E (p := p) ⟨Q,χ⟩ ↔ Block.belongs E (p := p) ⟨Q,Y⟩ := by
  let h := QuotientGroup.mk'_surjective (Q.val.subgroupOf (N Q.val))
  exact ((m.inflate (π Q.val) h).selected (cut_central _ he)).symm.trans
    (selected_inflate (π Q.val) h (cut _ E) Y.val)

omit [CharP k p] [IsAlgClosed k] in
theorem matches_pull (e : g • Q = R) {χ : ZChar p F (Local R.val)}
    {Y : ProjectiveClasses k (Local R.val)} (m : Matches σ Y.val (ordinaryClass χ)) :
    Matches σ (Weight.pull e Y).val (ordinaryClass (Ordinary.pull e χ)) := by
  have hf : Surjective (Weight.transport e).toMonoidHom := (Weight.transport e).surjective
  have hc : ordinaryClass (Ordinary.pull e χ) =
      inflate (Weight.transport e).toMonoidHom hf (ordinaryClass χ) := by
    apply character_injective
    rw [ordinaryClass_char,character_inflate,ordinaryClass_char]
    rfl
  rw [hc]
  exact m.inflate _ _

theorem assigned_conjugate (σ : Integers F →+* k) (he : Central E)
    {X Z : Ordinary.Pair p F G} (h : Ordinary.Conjugate X Z) :
    Assigned σ E X ↔ Assigned σ E Z := by
  obtain ⟨g,e,heq⟩ := h
  obtain ⟨Y,hY⟩ := (correspondence (G := Local Z.1.val) p σ).surjective Z.2
  have m := (matches_iff σ Y _).mpr hY
  have n := matches_pull e m
  rw [heq] at n
  exact (assignment_iff (Q := X.1) (Y := Weight.pull e Y) he n).trans
    ((belongs_iff he (X := ⟨X.1, Weight.pull e Y⟩) (Y := ⟨Z.1,Y⟩)
      ⟨g,e,rfl⟩).trans (assignment_iff (Q := Z.1) (Y := Y) he m).symm)

/-- Membership is independent of the representative of an ordinary weight. -/
def assigned (σ : Integers F →+* k) (he : Central E) : Ordinary.Classes p F G → Prop :=
  Quotient.lift (Assigned σ E) (fun _ _ h => propext (assigned_conjugate σ he h))

/-- Transport between the two local descriptions of a weight in a specified block. -/
def weightCorrespondence (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (he : Central E) :
    WeightClasses p he ≃ {W : Ordinary.Classes p F G // assigned σ he W} := by
  let e : WeightClass p k G ≃ Ordinary.Representatives p F G :=
    Equiv.sigmaCongrRight fun _ => correspondence p σ
  let t := e.trans (Ordinary.orbitEquiv p F G)
  let f := Weight.orbitEquiv p k G
  have h (A : WeightClass p k G) :
      weightSelected he (f A) ↔ assigned σ he (t A) := by
    have m := (matches_iff σ A.2 (correspondence p σ A.2)).mpr rfl
    exact (assignment_iff (Q := A.1.out) (Y := A.2) he m).symm
  refine (f.symm.trans t).subtypeEquiv fun W => ?_
  obtain ⟨a,rfl⟩ := f.surjective W
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact h a

end

/-! ## Brauer induction on the whole centre -/

variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]
variable {E : k[G]}

/-- The central character of the inflated ordinary character, evaluated on the
coefficient restriction of a central element. -/
def inducedValue (σ : Integers F →+* k) (W : Ordinary.Pair p F G) (a : k[G]) : k :=
  residue σ (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2))
    (cut (N W.1.val) a)

/-- The central-character definition of block induction, tested on the whole centre. -/
def Induces (σ : Integers F →+* k) (E : k[G]) (W : Ordinary.Pair p F G) : Prop :=
  ∀ a : k[G], Central a → ∀ X : SimpleClass k G, Selected E X →
    act X a = inducedValue σ W a • 1

theorem assigned_iff_induces (σ : Integers F →+* k) (h : IsBlock E) (W : Ordinary.Pair p F G) :
    Assigned σ E W ↔ Induces σ E W := by
  constructor
  · intro hw a ha X hx
    obtain ⟨Y,hy⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
    have m := (matches_iff σ Y _).mpr hy
    have sy : Selected (atSubgroup W.1.val E) Y.val :=
      (assignment_iff (Q := W.1) (Y := Y) h.central m).mp hw
    obtain ⟨r,hr⟩ := central_scalar X ha
    have hy' := h.local_scalar hx W.1.property sy ha hr
    let f := π W.1.val
    have hf : Surjective f := QuotientGroup.mk'_surjective _
    have hv : act Y.val (atSubgroup W.1.val a) = inducedValue σ W a • 1 :=
      (scalar_inflate f hf (cut _ a) Y.val _).mp
        ((m.inflate f hf).action (cut_central _ ha))
    have eq : r = inducedValue σ W a :=
      smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y.val)) ≠ 0) (hy'.symm.trans hv)
    rw [hr,eq]
  · intro hw
    obtain ⟨X,hx⟩ := h.simple
    have he := hw E h.central X hx
    change inducedValue σ W E = 1
    exact smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
      (he.symm.trans ((show act X E = 1 from hx).trans (one_smul k _).symm))

theorem weight_induction (σ : Integers F →+* k) (h : IsBlock E) (W : Ordinary.Pair p F G) :
    assigned σ h.central (Quotient.mk _ W) ↔ Induces σ E W :=
  assigned_iff_induces σ h W

end AWC.Block.Character
