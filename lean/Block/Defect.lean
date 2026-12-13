module

public import Block.Residue

/-! # Ordinary defect zero and modular projectivity -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {p : ℕ} {F k G : Type u} [Field F] [IsAlgClosed F]
    [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {σ : Integers F →+* k} {X : SimpleClass F G} {Y Z : SimpleClass k G}

/-- A modular projective simple is isolated by the transfer of a trace-dual element. -/
theorem Matches.unique (m : Matches σ Y X) (h : Y ∈ ProjectiveClasses k G)
    (n : Matches σ Z X) : Z = Y := by
  by_contra e
  obtain ⟨a,ha⟩ := traces_surjective (Pi.single Y 1 : SimpleClass k G → k)
  have hz := n.action (transfer_central a)
  rw [transfer_eq,ha,Pi.single_eq_of_ne e,zero_mul,zero_smul] at hz
  have hz' := (smul_eq_zero.mp hz.symm).resolve_right one_ne_zero
  have hy := m.action (transfer_central a)
  rw [transfer_eq,ha,Pi.single_eq_same,one_mul,hz',zero_smul] at hy
  exact smul_ne_zero ((factor_ne Y).mpr h) one_ne_zero hy

theorem cast_commSum (R : Type*) [CommRing R] : fromInt R (commSum ℤ G) = commSum R G := by
  let _ := Fintype.ofFinite G
  simp only [commSum_eq,transfer_apply,of_apply,fromInt,map_sum,map_mul,mapRingHom_single,map_one]

variable [CharZero F] [CharP k p]

/-- The square of the index is the scalar of the integral commutator sum. -/
theorem Matches.defect (m : Matches σ Y X) :
    Y ∈ ProjectiveClasses k G ↔ ¬ p ∣ index X := by
  have h := m _ commSum_central ((index X : Integers F)^2) (by
    rw [cast_commSum,comm_action,factor_eq_cast]
    simp)
  rw [cast_commSum,comm_action,map_pow,map_natCast] at h
  have he : factor Y ^ 2 = (index X : k)^2 :=
    smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0) h
  rw [← factor_ne,← CharP.cast_eq_zero_iff k p]
  exact ⟨fun a b => pow_ne_zero 2 a (he.trans (by rw [b];simp)),fun a b =>
    pow_ne_zero 2 a (he.symm.trans (by rw [b];simp))⟩

end AWC.Block.Character
