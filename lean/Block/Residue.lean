-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.IntegralCharacters
public import Block.Local
public import AWC.Transfer

/-! # The reduced ordinary central character -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character

section
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {F k G : Type u} [Field F] [Field k] [Group G] [Finite G]

/-- The integral class sum at c. -/
def classSum (c : ConjClasses G) : ℤ[G] :=
  fromCoeffs fun g => if ConjClasses.mk g = c then 1 else 0

theorem classSum_central (c : ConjClasses G) : Central (classSum c) :=
  central_of_coeff fun x y h => by simp only [classSum,coeff_fromCoeffs,h]

theorem central_expansion [Fintype (ConjClasses G)] {E : k[G]} (h : Central E) :
    (∑ c : ConjClasses G, E.coeff (rep c) • fromInt k (classSum c)) = E := by
  ext g
  rw [coeff_sum,_root_.sum_apply,Finset.sum_eq_single (ConjClasses.mk g)]
  · simp only [coeff_smul,_root_.smul_apply,fromInt,coeff_mapRingHom,classSum,coeff_fromCoeffs,
      ite_true,map_one,smul_eq_mul,mul_one]
    exact h.coeff (mk_rep _)
  · intro c _ hn
    simp [fromInt,classSum,Ne.symm hn]
  · simp

variable [IsAlgClosed F]

/-- The ordinary central character, evaluated on an integral class sum. -/
def value (X : SimpleClass F G) (c : ConjClasses G) : Integers F :=
  (scalar_exists X (classSum_central c)).choose

theorem value_spec (X : SimpleClass F G) (c : ConjClasses G) :
    act X (fromInt F (classSum c)) = (value X c : F) • 1 :=
  (scalar_exists X (classSum_central c)).choose_spec

/-- Reduce the ordinary central character on class sums and extend linearly. -/
def residue (σ : Integers F →+* k) (X : SimpleClass F G) (E : k[G]) : k :=
  let _ := Fintype.ofFinite (ConjClasses G)
  ∑ c : ConjClasses G, E.coeff (rep c) * σ (value X c)

variable {σ : Integers F →+* k} {X : SimpleClass F G} {Y : SimpleClass k G} {E : k[G]}

theorem Matches.action (m : Matches σ Y X) (h : Central E) :
    act Y E = residue σ X E • 1 := by
  let _ := Fintype.ofFinite (ConjClasses G)
  conv => lhs; rw [← central_expansion h,map_sum]
  rw [residue,Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_smul,m _ (classSum_central c) _ (value_spec X c),mul_smul]

theorem Matches.selected (m : Matches σ Y X) (h : Central E) :
    Selected E Y ↔ residue σ X E = 1 := by
  rw [Selected,m.action h]
  exact ⟨fun he => smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0)
    (he.trans (one_smul _ _).symm),fun he => by rw [he,one_smul]⟩

end

/-! ## Orthogonality over the algebraic integers -/

open MonoidAlgebra
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {F k G : Type u} [Field F] [IsAlgClosed F] [Field k] [Group G] [Finite G]

/-- The ordinary central scalar of an element over the algebraic integers
reduces by the class-sum formula. -/
theorem residue_integral (σ : Integers F →+* k) (X : SimpleClass F G)
    {a : (Integers F)[G]} (ha : Central a) (t : Integers F)
    (h : act X (mapRingHom G (inclusion F) a) = (t : F) • 1) :
    residue σ X (mapRingHom G σ a) = σ t := by
  let _ := Fintype.ofFinite (ConjClasses G)
  have m : Matches (inclusion F) X X := fun _ _ _ e => e
  rw [m.action (map_central _ ha)] at h
  have e := smul_left_injective F (one_ne_zero : (1 : Module.End F (M X)) ≠ 0) h
  have ht : ∑ c : ConjClasses G, a.coeff (rep c) * value X c = t := by
    apply (show Function.Injective (inclusion F) from Subtype.val_injective)
    simp only [residue,coeff_mapRingHom] at e
    simp only [map_sum,map_mul]
    exact e
  rw [← ht,residue,map_sum]
  simp only [coeff_mapRingHom,map_mul]

def integralChar (X : SimpleClass F G) (g : G) : Integers F :=
  ⟨character X g, X.out.ρ.isIntegral_character g⟩

/-- The unnormalised character sum has integral coefficients even when
the degree is divisible by p. -/
def dualSum (X : SimpleClass F G) : (Integers F)[G] :=
  fromCoeffs fun g => integralChar X g⁻¹

omit [IsAlgClosed F] in
theorem dualSum_central (X : SimpleClass F G) : Central (dualSum X) := by
  apply central_of_coeff
  intro x y h
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [dualSum, coeff_fromCoeffs, coeff_fromCoeffs]
  apply Subtype.ext
  simpa [integralChar,character,mul_assoc] using (X.out.ρ.char_conj x⁻¹ g).symm

variable [CharZero F]

theorem dualSum_action (X Z : SimpleClass F G) :
    act Z (mapRingHom G (inclusion F) (dualSum X)) =
      ((if X = Z then index X else 0 : ℕ) : F) • 1 := by
  let _ := Fintype.ofFinite G
  have hn : (Nat.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  obtain ⟨s,hs⟩ := central_scalar Z (map_central (inclusion F) (dualSum_central X))
  rw [hs]
  congr 1
  have he : Nonempty (X.out.ρ.Equiv Z.out.ρ) ↔ X = Z := by
    rw [← Irrep.cls_eq_iff]
    change Quotient.mk _ X.out = Quotient.mk _ Z.out ↔ _
    rw [Quotient.out_eq,Quotient.out_eq]
  have h := Representation.char_orthonormal Z.out.ρ X.out.ρ
  rw [if_congr he rfl rfl] at h
  replace h := (mul_inv_cancel_left₀ hn _).symm.trans (congrArg ((Nat.card G : F) * ·) h)
  have ht : traces (mapRingHom G (inclusion F) (dualSum X)) Z =
      ∑ g : G, Z.out.ρ.character g * X.out.ρ.character g⁻¹ := by
    rw [← expansion (mapRingHom G (inclusion F) (dualSum X)), map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul,Pi.smul_apply,trace_character,smul_eq_mul,mul_comm,
      coeff_mapRingHom,dualSum,coeff_fromCoeffs]
    rfl
  rw [traces_apply,hs,map_smul,LinearMap.trace_one,smul_eq_mul,h] at ht
  apply mul_right_cancel₀ (show (degree Z : F) ≠ 0 from Nat.cast_ne_zero.mpr (degree_pos Z).ne')
  change s * (degree Z : F) = _ at ht
  rw [ht]
  by_cases hz : X = Z
  · subst Z
    simp [← Nat.cast_mul,index_mul]
  simp [hz]

/-- In defect zero the reduced character sum is non-nilpotent. Each
power still has nonzero central scalar on X after reduction. -/
theorem dualSum_pow_ne (σ : Integers F →+* k) (X : SimpleClass F G)
    (h : (index X : k) ≠ 0) (n : ℕ) : mapRingHom G σ (dualSum X) ^ n ≠ 0 := by
  have e := residue_integral σ X ((dualSum_central X).pow n) ((index X : Integers F)^n)
    (by rw [map_pow,map_pow,dualSum_action,smul_pow]; simp)
  rw [map_pow,map_pow,map_natCast] at e
  intro hz
  rw [hz] at e
  exact pow_ne_zero n h (e.symm.trans (by simp [residue]))

end AWC.Block.Character
