module

public import AWC.IndependentColumns

/-! # Degree over the power subfield is unchanged by finite extension -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L]


theorem range_rank (K L : Type*) [Field K] [Field L] [Algebra K L] :
    finrank (algebraMap K L).fieldRange L = finrank K L := by
  have he := lift_rank_eq_of_equiv_equiv (algebraMap K L).rangeRestrictField (AddEquiv.refl L)
    (algebraMap K L).rangeRestrictField_bijective
    (fun c x => by rw [AddEquiv.refl_apply,AddEquiv.refl_apply,Algebra.smul_def]; rfl)
  simpa only [finrank, Cardinal.toNat_lift] using (congrArg Cardinal.toNat he).symm

theorem image_rank (f : K →+* L) (D : Subfield K) :
    finrank (D.map f) L = finrank D K * finrank f.fieldRange L := by
  rw [RingHom.fieldRange_eq_map]
  have h : D.map f ≤ Subfield.map f ⊤ := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨x,trivial,rfl⟩
  rw [← Subfield.relfinrank_mul_finrank_top h,Subfield.relfinrank_map_map,
    Subfield.relfinrank_top_right]

def powerDegree (K : Type*) [Field K] (p s : ℕ) [ExpChar K p] :=
  finrank (iterateFrobenius K p s).fieldRange K

theorem powerDegree_finite (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (p s : ℕ) [ExpChar K p] [ExpChar L p] :
    powerDegree L p s = powerDegree K p s := by
  have h : (algebraMap K L).fieldRange.map (iterateFrobenius L p s) =
      (iterateFrobenius K p s).fieldRange.map (algebraMap K L) := by
    ext z
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨_,⟨c,rfl⟩,RingHom.map_iterateFrobenius _ _ _ _⟩
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨_,⟨c,rfl⟩,(RingHom.map_iterateFrobenius _ _ _ _).symm⟩
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L))
  unfold powerDegree
  rw [mul_comm (finrank K L) (finrank (iterateFrobenius K p s).fieldRange K),
    ← range_rank K L,← image_rank,← image_rank,h]

end AWC.Curve
