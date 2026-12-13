module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.KummerPolynomial

/-! # Field degrees of sets of marked functions -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField Polynomial
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

def layer (K : Type*) [Field K] [Algebra K L] (u : I → L) (s : Finset I) :
    IntermediateField K L := IntermediateField.adjoin K (u '' (s : Set I))

def degree (K : Type*) [Field K] [Algebra K L] (u : I → L) (s : Finset I) :=
  finrank K (layer K u s)

theorem layer_mono {s t : Finset I} (h : s ⊆ t) (u : I → L) :
    layer K u s ≤ layer K u t :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

@[simp] theorem degree_empty (K : Type*) [Field K] [Algebra K L] (u : I → L) :
    degree K u ∅ = 1 := by
  rw [degree,layer,Finset.coe_empty,Set.image_empty,adjoin_empty,IntermediateField.finrank_bot]

theorem degree_insert [DecidableEq I] (K : Type*) [Field K] [Algebra K L] (u : I → L)
    (s : Finset I) (i : I) :
    degree K u (insert i s) = degree K u s * finrank (layer K u s) (layer K u s)⟮u i⟯ := by
  rw [degree,degree,finrank_mul_finrank]
  change finrank K (layer K u (insert i s)) =
    finrank K (IntermediateField.restrictScalars K (layer K u s)⟮u i⟯)
  rw [layer,layer,adjoin_adjoin_left, Finset.coe_insert,Set.image_insert_eq,Set.union_comm,
    Set.singleton_union]

theorem simple_bound {Q : ℕ} (hq : Q ≠ 0) {x : L} (h : ∃ c : K, algebraMap K L c = x^Q) :
    finrank K K⟮x⟯ ≤ Q := by
  obtain ⟨c,hc⟩ := h
  have he : aeval x (X^Q - C c) = 0 := by simp [hc]
  have hi : IsIntegral K x := ⟨_,monic_X_pow_sub_C c hq,he⟩
  rw [adjoin.finrank hi]
  exact (natDegree_le_of_dvd (minpoly.dvd K x he)
    (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hq) c)).trans_eq (natDegree_X_pow_sub_C c)

theorem simple_anti {E F : IntermediateField K L} (h : E ≤ F) (x : L)
    [FiniteDimensional K L] : finrank F F⟮x⟯ ≤ finrank E E⟮x⟯ := by
  let _ := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi := Algebra.IsIntegral.isIntegral (R := E) x
  rw [adjoin.finrank hi,adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  exact (natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower E F x)
    ((minpoly.monic hi).map _).ne_zero).trans (natDegree_map_le)

theorem simple_step (E : IntermediateField K L) {Q : ℕ} (hq : Q ≠ 0) {x : L}
    (h : ∃ c : K, algebraMap K L c = x^Q) : finrank E E⟮x⟯ ≤ Q := by
  obtain ⟨c,hc⟩ := h
  exact simple_bound hq ⟨algebraMap K E c, hc⟩

theorem degree_bound {Q : ℕ} (hq : Q ≠ 0) (u : I → L) (s : Finset I)
    (h : ∀ i, ∃ c : K, algebraMap K L c = u i ^ Q) :
    degree K u s ≤ Q^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [degree_insert,Finset.card_insert_of_notMem hi,pow_succ]
    exact Nat.mul_le_mul ih (simple_step _ hq (h i))

end AWC.Curve
