module

public import AWC.RRBound
public import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable

/-! # Ramification and the degrees of the lifts of rational places -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
variable {I : Type*} [FiniteDimensional S C] [FiniteDimensional E L]
    {x : Eˣ} {c : I → S}


omit [FiniteDimensional S C] in
def above (x : Eˣ) (c : I → S) (P : I → Place C L)
    (hi : Function.Injective P)
    (ho : ∀ i, 0 < (Place.restrict S E (P i)).ord (localCoord (x:E) c i)) :
    Marks C (liftUnit L x) c where
  P := P
  distinct := hi
  r i := Place.ramificationIdx E (P i)
  pos _ := Place.ramificationIdx_pos E _
  ord i := by
    have h : localCoord (liftUnit L x : L) c i = algebraMap E L (localCoord (x:E) c i) := by
      rw [localCoord,localCoord,map_sub,← IsScalarTower.algebraMap_apply]; rfl
    rw [h,Place.ord_algebraMap_restrict S E]
    have hh := ho i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ (Place.restrict S E (P i)).ord (localCoord (x:E) c i) by omega)
      (Int.natCast_nonneg (Place.ramificationIdx E (P i)))

theorem above_ef [IsPurelyInseparable E L] (hE : IsFunctionField S E)
    (P : Place C L) (hp : (Place.restrict S E P).degree = 1) :
    Place.ramificationIdx E P * Marks.f S P = finrank E L := by
  rw [Marks.f,Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict S E P,
    hp,mul_one,Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable S E hE]

theorem extend_estimate [Fintype I] (T : Finset I) {h d : ℕ} (ht : Fintype.card I - T.card ≤ h)
    (f : I → ℕ) {ν : ℤ} (he : (∑ i : T, ((d-f i.val : ℕ) : ℤ)) ≤ ν) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + h*d := by
  classical
  let g := fun i => ((d-f i : ℕ) : ℤ)
  have h₁ : T.sum g ≤ ν := by rw [Finset.sum_subtype T (fun i => Iff.rfl) g]; exact he
  have h₂ : Tᶜ.sum g ≤ h*d := by
    have hn := Finset.sum_le_card_nsmul (Tᶜ) g (d : ℤ) (fun i _ => by dsimp [g]; omega)
    rw [Finset.card_compl,nsmul_eq_mul] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Int.natCast_nonneg d))
  rw [← Finset.sum_add_sum_compl T g]
  exact add_le_add h₁ h₂

end AWC.Curve
