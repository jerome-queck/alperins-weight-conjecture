-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.OrdinaryCharacters
public import Block.ReductionPlace
public import Mathlib.RepresentationTheory.Maschke

/-! # Integral central characters -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u

section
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

end

/-! ## Every modular central character comes from an ordinary one -/

variable {F k G : Type u} [Field F] [Field k] [Group G]
abbrev inclusion (F : Type*) [Field F] : Integers F →+* F :=
  (integralClosure ℤ F).val.toRingHom

theorem map_injective {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (hi : Injective σ) : Injective (mapRingHom G σ) := by
  intro a b e
  ext g
  apply hi
  rw [← coeff_mapRingHom,← coeff_mapRingHom,e]

variable [IsAlgClosed k] [Finite G] {σ : Integers F →+* k}
    {Y : SimpleClass k G} {X : SimpleClass F G}

theorem separates (h : ¬ Matches σ Y X) :
    ∃ (a : (Integers F)[G]) (t : k), t ≠ 0 ∧
      act X (mapRingHom G (inclusion F) a) = 0 ∧ act Y (mapRingHom G σ a) = t • 1 := by
  unfold Matches at h
  push Not at h
  obtain ⟨b,hb,r,e,n⟩ := h
  obtain ⟨s,hs⟩ := central_scalar Y (map_central (Int.castRingHom k) hb)
  refine ⟨fromInt (Integers F) b - algebraMap (Integers F) (Integers F)[G] r, s - σ r,
    sub_ne_zero.mpr (fun h => n (hs.trans (by rw [h]))),?_,?_⟩
  · rw [map_sub,map_cast,map_scalar,map_sub,map_smul,map_one,e]
    exact sub_self _
  · rw [map_sub,map_cast,map_scalar,map_sub,map_smul,map_one,fromInt,hs]
    exact (sub_smul s (σ r) (1 : Module.End k (M Y))).symm

theorem separates_set (h : ∀ X : SimpleClass F G, ¬ Matches σ Y X)
    (s : Finset (SimpleClass F G)) : ∃ (a : (Integers F)[G]) (t : k), t ≠ 0 ∧
      (∀ X ∈ s, act X (mapRingHom G (inclusion F) a) = 0) ∧
      act Y (mapRingHom G σ a) = t • 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,one_ne_zero,by simp,by simp⟩
  | @insert X s _ ih =>
    obtain ⟨a,t,ht,e,m⟩ := ih
    obtain ⟨b,u,hu,f,n⟩ := separates (h X)
    refine ⟨b*a,u*t,mul_ne_zero hu ht,?_,?_⟩
    · intro Z hz
      rw [map_mul,map_mul]
      rcases Finset.mem_insert.mp hz with rfl|hs
      · rw [f,zero_mul]
      rw [e Z hs,mul_zero]
    · rw [map_mul,map_mul,n,m,smul_mul_assoc,one_mul,mul_smul]

variable [CharZero F]

/-- A product of separating central elements would vanish in characteristic
zero but act invertibly in characteristic p. -/
theorem matches_exists (σ : Integers F →+* k) (Y : SimpleClass k G) :
    ∃ X : SimpleClass F G, Matches σ Y X := by
  let _ := Fintype.ofFinite (SimpleClass F G)
  by_contra! h
  obtain ⟨a,t,ht,e,m⟩ := separates_set h Finset.univ
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have z := (act_zero_iff _).mp fun X => e X (Finset.mem_univ X)
  rw [IsSemisimpleRing.jacobson_eq_bot] at z
  have ha : a = 0 := map_injective (G := G) (inclusion F) Subtype.val_injective
    ((show mapRingHom G (inclusion F) a = 0 from z).trans (map_zero _).symm)
  rw [ha,map_zero,map_zero] at m
  exact (smul_ne_zero ht one_ne_zero) m.symm

end AWC.Block.Character
