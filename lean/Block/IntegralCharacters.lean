module

public import Block.ReductionPlace

/-! # Integral central characters -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
section
variable {G R S : Type*} [Group G] [CommRing R] [CommRing S]

theorem map_central (f : R →+* S) {a : R[G]} (ha : Central a) :
    Central (mapRingHom G f a) :=
  central_of_coeff fun x y h => by rw [coeff_mapRingHom,coeff_mapRingHom,ha.coeff h]

abbrev fromInt (k : Type*) [CommRing k] : ℤ[G] →+* k[G] := mapRingHom G (Int.castRingHom k)

theorem map_cast (f : R →+* S) (a : ℤ[G]) :
    mapRingHom G f (fromInt R a) = fromInt S a := by
  ext g
  simp [fromInt]

theorem map_scalar (f : R →+* S) (r : R) :
    mapRingHom G f (algebraMap R R[G] r) = f r • (1 : S[G]) := by
  rw [Algebra.algebraMap_eq_smul_one,one_def,one_def,smul_single,smul_single,smul_eq_mul,smul_eq_mul,mul_one,mul_one,mapRingHom_single]

end

variable {F k G : Type u} [Field F] [IsAlgClosed F] [Field k] [IsAlgClosed k]
    [Group G] [Finite G]

/-- Schur's scalar of an integral central element is an algebraic integer. -/
theorem scalar_exists (X : SimpleClass F G) {a : ℤ[G]} (ha : Central a) :
    ∃ r : Integers F, act X (fromInt F a) = (r : F) • 1 := by
  obtain ⟨r,hr⟩ := central_scalar X (map_central (Int.castRingHom F) ha)
  have hi := (IsIntegral.of_finite ℤ a).map (fromInt F).toIntAlgHom
  have hj : IsIntegral ℤ (act X (fromInt F a)) := IsIntegral.map (act X) hi
  rw [hr,← Algebra.algebraMap_eq_smul_one] at hj
  exact ⟨⟨r,isIntegral_algebraMap_iff.mp hj⟩,hr⟩

/-- Agreement on the integral centre after reduction. -/
def Matches (σ : Integers F →+* k) (Y : SimpleClass k G) (X : SimpleClass F G) : Prop :=
  ∀ a : ℤ[G], Central a → ∀ r : Integers F, act X (fromInt F a) = (r : F) • 1 →
    act Y (fromInt k a) = σ r • 1

end AWC.Block.Character
