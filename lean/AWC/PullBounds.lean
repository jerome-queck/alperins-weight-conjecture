module

public import AWC.RootBounds

/-! # Pulling a pole bound with a reduced vanishing condition across a finite map -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]


def pull (C L : Type*) [Field C] [Field L] [Algebra S C] [Algebra C L]
    [Algebra S L] [Algebra E L] [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] (D : Divisor S E) (A : Finset (Place S E)) :=
  Divisor.conorm C L D - ofFinset (fibre C L A)

theorem order_scale {e : ℕ} (he : 0 < e) {d v δ : ℤ} (hd : δ = 0 ∨ δ = 1) :
    -((e:ℤ)*d-δ) ≤ e*v ↔ -(d-δ) ≤ v := by
  have hp : (0:ℤ) < e := by omega
  rcases hd with rfl | rfl
  · rw [sub_zero,sub_zero,← mul_neg,mul_le_mul_iff_right₀ hp]
  · have hh : 0 < (e:ℤ) * (d+v) ↔ 0 < d+v := mul_pos_iff_of_pos_left hp
    rw [mul_add] at hh
    omega

theorem order_pull (D : Divisor S E) (A : Finset (Place S E)) (P : Place C L) (z : E) :
    -(pull C L D A).coeff P ≤ P.ord (algebraMap E L z) ↔
      -(D - ofFinset A).coeff (Place.restrict S E P) ≤ (Place.restrict S E P).ord z := by
  classical
  simp only [pull,coeff_sub,Divisor.coeff_conorm,coeff_ofFinset,mem_fibre,
    Place.ord_algebraMap_restrict S E]
  apply order_scale (Place.ramificationIdx_pos E P)
  split <;> simp

theorem pull_mem [FiniteDimensional S C] (hL : IsFunctionField C L)
    (D : Divisor S E) (A : Finset (Place S E)) (z : E) :
    algebraMap E L z ∈ riemannRochSpace (pull C L D A) ↔ z ∈ riemannRochSpace (D - ofFinset A) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [mem_riemannRochSpace_iff_neg_le_ord ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hz),mem_riemannRochSpace_iff_neg_le_ord hz]
  constructor
  · intro h Q
    obtain ⟨P,rfl⟩ := Place.restrict_surjective (k := S) (F := E) hL Q
    exact (order_pull D A P z).mp (h P)
  · exact fun h P => (order_pull D A P z).mpr (h _)

end AWC.Curve
