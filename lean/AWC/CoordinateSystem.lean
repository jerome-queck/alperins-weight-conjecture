module

public import AWC.Coordinate

/-! # A simultaneous system of columns over the Frobenius subfield -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}


structure CoordinateSystem (p s : ℕ) [ExpChar S p] [ExpChar L p] (x : L) (c : I → S)
    (J : Type*) where
  b : J → S
  independent : ∀ i, LinearIndependent (iterateFrobenius L p s).fieldRange
    (col (p^s) (algebraMap S L ∘ b) (localCoord x c i))
  change : ∀ i j, window (iterateFrobenius S p s).fieldRange (p^s)
      (algebraMap S L ∘ b) (localCoord x c i) ≤
    window (iterateFrobenius S p s).fieldRange (p^s) (algebraMap S L ∘ b) (localCoord x c j)

theorem coordinates [Fintype I] [Nonempty I] [FiniteDimensional E L] [ExpChar S p] [ExpChar L p]
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] (h : TauCeti.IsFunctionField S L)
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y))
    (hd : finrank (iterateFrobenius L p s).fieldRange
        (IntermediateField.adjoin (iterateFrobenius L p s).fieldRange (Set.range (localCoord x c))) =
      (p^s)^Fintype.card I) :
    ∃ m n : ℕ, Nonempty (CoordinateSystem p s x c (Fin m × Fin n)) ∧
      Nonempty (Fin m × Fin n) ∧ powerDegree S p s ≤ Fintype.card (Fin m × Fin n)*finrank E L := by
  let k := (iterateFrobenius S p s).fieldRange
  let A := (iterateFrobenius L p s).fieldRange
  let _ := ((algebraMap k L).codRestrict A (power_inclusion S L p s)).toAlgebra
  let _ : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ := powerDegree_pos h p s
  have he (i j : I) : localCoord x c i = localCoord x c j + algebraMap S L (c j - c i) := by
    rw [localCoord,localCoord,map_sub]; abel
  have hs (a : S) : ∃ z : k, algebraMap k S z = a ^ (p^s) :=
    ⟨(iterateFrobenius S p s).rangeRestrictField a,rfl⟩
  have hu (i : I) : ∃ z : A, algebraMap A L z = localCoord x c i ^ (p^s) :=
    ⟨(iterateFrobenius L p s).rangeRestrictField _,rfl⟩
  obtain ⟨m,n,b,hi,hc,hb⟩ :=
    independent_columns c _ he (pow_pos (expChar_pos S p) s).ne' hs hu hd
  have hr := coord_rank h x c hsep hb
  refine ⟨m,n,⟨⟨b,hi,hc⟩⟩,Fintype.card_pos_iff.mp ?_,hr⟩
  exact (Nat.pos_of_mul_pos_right (lt_of_lt_of_le
    (finrank_pos (R := k) (M := S)) hr))

end AWC.Curve
