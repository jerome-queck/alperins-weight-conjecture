module

public import AWC.LabelField

/-! # The number of marks that must be omitted is uniformly bounded -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}

variable [Fintype I] [hp : Fact p.Prime] [ExpChar L p] [ExpChar S p]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}

theorem select_labels (x : L) (c : I → S) (hf : TauCeti.IsFunctionField S L)
    (hs : powerDegree S p s = (p^s)^Fintype.card I)
    (hsep : ∀ y : E, IsSeparable (markedField K x c) (algebraMap E L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank E L → j ≤ h) :
    ∃ T : Finset I, Fintype.card I - T.card ≤ h ∧
      finrank (iterateFrobenius L p s).fieldRange (shifts p s x (fun i : T => c i.val)) =
        (p^s)^Fintype.card T := by
  let A := (iterateFrobenius L p s).fieldRange
  have hq := pow_pos hp.out.pos s
  let _ : FiniteDimensional (iterateFrobenius S p s).fieldRange S :=
    Module.finite_of_finrank_pos (show 0 < powerDegree S p s from hs.symm ▸ pow_pos hq _)
  let _ := powerDegree_pos hf p s
  let _ := pure_fieldRange L p s
  let _ := (algebraMap A L).expChar (algebraMap A L).injective p
  have hr := marked_remainder (s := s) x c hsep hd
  have hl : (p^s)^(Finset.univ : Finset I).card ≤ p^h * degree A (localCoord x c) (Finset.univ : Finset I) := by
    rw [Finset.card_univ,degree,layer,Finset.coe_univ,Set.image_univ]
    change _ ≤ p^h * finrank A (shifts p s x c)
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← hs,← powerDegree_function hf]
    change finrank A L ≤ _
    rw [← finrank_mul_finrank A (shifts p s x c) L, ← mul_assoc, mul_comm (p^s*p^h)]
    exact Nat.mul_le_mul_left _ hr
  have hu (i : I) : ∃ z : A, algebraMap A L z = localCoord x c i ^ (p^s) :=
    ⟨(iterateFrobenius L p s).rangeRestrictField _,rfl⟩
  obtain ⟨T,_,he,ht⟩ := select (localCoord x c) Finset.univ hu hl
  rw [Finset.card_univ] at ht
  refine ⟨T,ht,?_⟩
  rw [degree,layer, ← Set.range_domRestrict] at he
  rw [Fintype.card_coe]
  exact he

end AWC.Curve
