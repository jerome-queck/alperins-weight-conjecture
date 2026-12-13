module

public import Block.IntegralCharacters

/-! # Every modular central character comes from an ordinary one -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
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
