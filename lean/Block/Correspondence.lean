module

public import Block.Defect

/-! # Local correspondence for defect-zero characters -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]

def chooseOrdinary (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (Y : ProjectiveClasses k G) : DefectZero p F G :=
  ⟨(matches_exists σ Y.val).choose,
    ((matches_exists σ Y.val).choose_spec.defect (p := p)).mp Y.property⟩

theorem choose_matches (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (Y : ProjectiveClasses k G) : Matches σ Y.val (chooseOrdinary p σ Y).val :=
  (matches_exists σ Y.val).choose_spec

theorem choose_bijective (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k) :
    Bijective (chooseOrdinary (G := G) p σ) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,Ordinary.count p k F G⟩
  intro Y Z h
  have m := choose_matches p σ Y
  rw [h] at m
  exact Subtype.ext ((choose_matches p σ Z).unique Z.property m)

/-- The defect-zero correspondence for one reduction of the algebraic integers. -/
def correspondence (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k) :
    ProjectiveClasses k G ≃ ZChar p F G :=
  (Equiv.ofBijective _ (choose_bijective p σ)).trans (characterEquiv p)

def ordinaryClass (χ : ZChar p F G) := ((characterEquiv p).symm χ).val

theorem ordinaryClass_char (χ : ZChar p F G) : character (ordinaryClass χ) = χ.val :=
  congrArg Subtype.val ((characterEquiv p).apply_symm_apply χ)

theorem matches_iff (σ : Integers F →+* k) (Y : ProjectiveClasses k G) (χ : ZChar p F G) :
    Matches σ Y.val (ordinaryClass χ) ↔ correspondence p σ Y = χ := by
  have h (Z : ProjectiveClasses k G) :
      Matches σ Z.val (ordinaryClass (correspondence p σ Z)) := by
    unfold ordinaryClass correspondence
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact choose_matches p σ Z
  constructor
  · intro m
    obtain ⟨Z,rfl⟩ := (correspondence (G := G) p σ).surjective χ
    exact congrArg _ (Subtype.ext ((h Z).unique Z.property m))
  · rintro rfl
    exact h Y

end AWC.Block.Character
