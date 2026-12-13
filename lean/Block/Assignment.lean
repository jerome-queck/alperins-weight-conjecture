module

public import Block.ScalarInflation
public import Block.Statement

/-! # Ordinary weights by block -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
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

end AWC.Block.Character
