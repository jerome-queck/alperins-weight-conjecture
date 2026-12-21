-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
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

section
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

variable [CharZero F]

/-- Compare the two transfer scalars before testing projectivity. -/
theorem Matches.transfer_value (m : Matches σ Y X) (g : G) :
    character Y g * factor Y = σ (integralChar X g) * (index X : k) := by
  let _ := Fintype.ofFinite G
  have h (R : Type u) [Field R] :
      fromInt R (transfer (of ℤ G g)) = transfer (of R G g) := by
    simp only [transfer_apply,of_apply,fromInt,map_sum,map_mul,mapRingHom_single,map_one]
  have e := m _ (transfer_central (of ℤ G g)) (integralChar X g * index X) (by
    rw [h,transfer_eq,trace_character,factor_eq_cast]; simp [integralChar])
  rw [h, transfer_eq,trace_character,map_mul,map_natCast] at e
  exact smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0) e

variable [CharP k p]

/-- A match has defect zero exactly when the modular simple is projective. -/
theorem Matches.defect (m : Matches σ Y X) :
    Y ∈ ProjectiveClasses k G ↔ ¬ p ∣ index X := by
  rw [← factor_ne, ← CharP.cast_eq_zero_iff k p]
  constructor
  · intro hy h
    have hz : (LinearMap.proj Y).comp traces = 0 := by
      apply group_ext
      intro g
      change traces (of k G g) Y = 0
      rw [trace_character]
      exact (mul_eq_zero.mp ((m.transfer_value g).trans (by rw [h,mul_zero]))).resolve_right hy
    obtain ⟨a,ha⟩ := traces_surjective (Pi.single Y 1 : SimpleClass k G → k)
    have e : traces a Y = 0 := LinearMap.congr_fun hz a
    rw [ha,Pi.single_eq_same] at e
    exact one_ne_zero e
  intro hx h
  apply dualSum_pow_ne σ X hx 1
  rw [pow_one]
  ext g
  rw [coeff_mapRingHom,dualSum,coeff_fromCoeffs,coeff_zero,_root_.zero_apply]
  exact (mul_eq_zero.mp ((m.transfer_value g⁻¹).symm.trans (by rw [h,mul_zero]))).resolve_right hx

omit [IsAlgClosed k] in
/-- The reduced character sum detects precisely the matches of its character. -/
theorem Matches.detect (m : Matches σ Y X) (Z : SimpleClass F G) :
    act Y (mapRingHom G σ (dualSum Z)) =
        ((if Z = X then index Z else 0 : ℕ) : k) • 1 := by
  rw [m.action (map_central σ (dualSum_central Z)),
    residue_integral σ X (dualSum_central Z) ((if Z = X then index Z else 0 : ℕ) : Integers F)
      (by rw [dualSum_action]; congr 1),map_natCast]

end

/-! ## Local correspondence for defect-zero characters -/

variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]

def chooseOrdinary (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (Y : ProjectiveClasses k G) : DefectZero p F G :=
  ⟨(matches_exists σ Y.val).choose,
    ((matches_exists σ Y.val).choose_spec.defect (p := p)).mp Y.property⟩

theorem choose_matches (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k)
    (Y : ProjectiveClasses k G) : Matches σ Y.val (chooseOrdinary p σ Y).val :=
  (matches_exists σ Y.val).choose_spec

theorem choose_bijective (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k) :
    Bijective (chooseOrdinary (G := G) p σ) := by
  constructor
  · intro Y Z h
    have m := choose_matches p σ Y
    rw [h] at m
    exact Subtype.ext ((choose_matches p σ Z).unique Z.property m)
  intro X
  have hi := (CharP.cast_eq_zero_iff k p _).not.mpr X.property
  obtain ⟨n,hn⟩ := radical_nilpotence k G
  obtain ⟨Y,hy⟩ : ∃ Y : SimpleClass k G, act Y (mapRingHom G σ (dualSum X.val)) ≠ 0 :=
    not_forall.mp (fun h => dualSum_pow_ne σ X.val hi n (hn _ h))
  have eq (Z : SimpleClass F G) (m : Matches σ Y Z) : Z = X.val := by
    by_contra e
    exact hy (by rw [m.detect,ite_eq_right (Ne.symm e),Nat.cast_zero,zero_smul])
  obtain ⟨Z,m⟩ := matches_exists σ Y
  rw [eq Z m] at m
  let Y' : ProjectiveClasses k G := ⟨Y,(m.defect (p := p)).mpr X.property⟩
  exact ⟨Y',Subtype.ext (eq _ (choose_matches p σ Y'))⟩

/-- The defect-zero correspondence for one reduction of the algebraic integers. -/
def correspondence (p : ℕ) [Fact p.Prime] [CharP k p] (σ : Integers F →+* k) :
    ProjectiveClasses k G ≃ ZChar p F G :=
  (Equiv.ofBijective _ (choose_bijective p σ)).trans (characterEquiv p)

def ordinaryClass (χ : ZChar p F G) := ((characterEquiv p).symm χ).val

theorem ordinaryClass_char (χ : ZChar p F G) : character (ordinaryClass χ) = χ.val :=
  congrArg Subtype.val ((characterEquiv p).apply_symm_apply χ)

theorem matches_iff (σ : Integers F →+* k) (Y : ProjectiveClasses k G) (χ : ZChar p F G) :
    Matches σ Y.val (ordinaryClass χ) ↔ correspondence p σ Y = χ := by
  have h (Z : ProjectiveClasses k G) :
      Matches σ Z.val (ordinaryClass (correspondence p σ Z)) := by
    unfold ordinaryClass correspondence
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact choose_matches p σ Z
  constructor
  · intro m
    obtain ⟨Z,rfl⟩ := (correspondence (G := G) p σ).surjective χ
    exact congrArg _ (Subtype.ext ((h Z).unique Z.property m))
  · rintro rfl
    exact h Y

end AWC.Block.Character
