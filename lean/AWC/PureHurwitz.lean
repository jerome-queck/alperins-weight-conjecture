-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.InseparableGenus

/-! # Bounds on the different, with the equality case -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]

section
open WeilDivisor
variable [FiniteDimensional E L]
variable [Algebra.IsSeparable E L]

theorem different_bound (hE : IsFunctionField S E) (A : Finset (Place S E)) :
    Divisor.conorm C L (ofFinset A) ≤ Divisor.different C L hE + ofFinset (fibre C L A) := by
  classical
  intro Q
  change (Divisor.conorm C L (ofFinset A)).coeff Q ≤
    (Divisor.different C L hE + ofFinset (fibre C L A)).coeff Q
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre]
  by_cases h : Place.restrict S E Q ∈ A
  · simp only [ite_eq_left h,mul_one]
    exact Divisor.ramificationIdx_le_coeff_different_add_one C L hE Q
  · simp only [ite_eq_right h,mul_zero,add_zero]
    exact coeff_nonneg (Divisor.different_nonneg C L hE) Q

theorem different_charZero [CharZero S] (hE : IsFunctionField S E) (A : Finset (Place S E))
    (ha : ∀ Q : Place C L, Place.restrict S E Q ∉ A → Place.ramificationIdx E Q = 1) :
    Divisor.conorm C L (ofFinset A) = Divisor.different C L hE + ofFinset (fibre C L A) := by
  classical
  apply WeilDivisor.ext
  intro Q
  have he := (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hE Q).mpr
    (Place.isTame_of_charZero S E Q)
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre]
  by_cases h : Place.restrict S E Q ∈ A
  · rw [ite_eq_left h,mul_one,he]
  · rw [ite_eq_right h,mul_zero,add_zero]
    rw [ha _ h,Nat.cast_one] at he
    omega

theorem tame_of_equal (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (A : Finset (Place S E))
    (hd : Divisor.degree (Divisor.conorm C L (ofFinset A)) =
      Divisor.degree (Divisor.different C L hE + ofFinset (fibre C L A))) (Q : Place C L)
    (hq : Place.restrict S E Q ∈ A) : Place.IsTame S E Q := by
  classical
  have he := congrArg (fun D => WeilDivisor.coeff D Q)
    (degree_eq_of_le hL (different_bound (C := C) (L := L) hE A) hd)
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_add,mem_fibre,ite_eq_left hq,
    mul_one] at he
  exact (Divisor.coeff_different_add_one_eq_ramificationIdx_iff hE Q).mp he.symm

theorem tame_prime {p : ℕ} [CharP S p] {Q : Place C L} (h : Place.IsTame S E Q) :
    ¬ p ∣ Place.ramificationIdx E Q := by
  intro hp
  apply ((Place.isTame_iff S E Q).mp h).2
  change (Place.ramificationIdx E Q : (Place.restrict S E Q).ResidueField) = 0
  let _ := charP_of_injective_algebraMap
    (algebraMap S (Place.restrict S E Q).ResidueField).injective p
  exact (CharP.cast_eq_zero_iff _ p _).mpr hp

/-! ## Hurwitz with a reduced marked divisor -/

variable [FiniteDimensional S C] [Algebra.IsSeparable S C]

def markedNu (S : Type*) [Field S] [Algebra S C] (A : Finset (Place C L)) : ℤ :=
  nu S C L + reducedDegree S A

theorem marked_hurwitz (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E)) :
    markedNu S (fibre C L A) - finrank E L * markedNu S A =
      (finrank S C : ℤ) * (Divisor.degree (Divisor.different C L hE + ofFinset (fibre C L A)) -
        Divisor.degree (Divisor.conorm C L (ofFinset A))) := by
  rw [markedNu,markedNu,reducedDegree_self,nu,nu,reducedDegree,Module.finrank_self,Nat.cast_one,
    one_mul,hurwitz_genus_formula hE hL he hl,Divisor.degree_add,mul_sub (finrank S C : ℤ),
    Divisor.finrank_mul_degree_conorm C L hE]
  ring

theorem marked_le (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E)) :
    (finrank E L : ℤ) * markedNu S A ≤ markedNu S (fibre C L A) := by
  rw [← sub_nonneg,marked_hurwitz hE hL he hl]
  exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr
    (Divisor.degree_le_of_le (different_bound hE A)))

theorem marked_charZero [CharZero S] (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E))
    (ha : ∀ Q : Place C L, Place.restrict S E Q ∉ A → Place.ramificationIdx E Q = 1) :
    markedNu S (fibre C L A) = (finrank E L : ℤ) * markedNu S A := by
  rw [← sub_eq_zero,marked_hurwitz hE hL he hl,different_charZero hE A ha,sub_self,mul_zero]

theorem marked_tame (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (A : Finset (Place S E))
    (hu : markedNu S (fibre C L A) = (finrank E L : ℤ) * markedNu S A)
    (Q : Place C L) (hq : Place.restrict S E Q ∈ A) : Place.IsTame S E Q := by
  have hm := marked_hurwitz hE hL he hl A
  rw [hu,sub_self] at hm
  have h₀ : (finrank S C : ℤ) ≠ 0 := by exact_mod_cast (finrank_pos (R := S) (M := C)).ne'
  exact tame_of_equal hE hL A (sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_left h₀)).symm Q hq

end

/-! ## Degrees of the reduced fibres in the purely inseparable step -/

section
open WeilDivisor
variable [FiniteDimensional E L]

variable {I : Type*} [Fintype I] [IsPurelyInseparable E L] [FiniteDimensional S C]

theorem unique_lifts (hL : IsFunctionField C L) {P : I → Place S E}
    (hi : Function.Injective P) :
    ∃ Q : I → Place C L, Function.Injective Q ∧ (∀ i, Place.restrict S E (Q i) = P i) ∧
      fibre C L (labels P) = labels Q := by
  have hb := Place.restrict_bijective_of_isPurelyInseparable S E hL
  choose Q hQ using fun i => hb.surjective (P i)
  refine ⟨Q,?_,hQ,?_⟩
  · intro i j he
    apply hi
    rw [← hQ i,← hQ j,he]
  · ext R
    rw [mem_fibre,mem_labels,mem_labels]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,hb.injective ((hQ i).trans hi)⟩,
      fun ⟨i,hi⟩ => ⟨i,(hQ i).symm.trans (congrArg (fun R : Place C L => Place.restrict S E R) hi)⟩⟩

omit [IsPurelyInseparable E L] [FiniteDimensional S C] [Algebra S L] [IsScalarTower S C L] in
theorem labels_sum {P : I → Place C L} (hi : Function.Injective P) :
    reducedDegree S (labels P) = ∑ i, ((Marks.f S (P i) : ℕ) : ℤ) := by
  classical
  rw [reducedDegree_sum,labels,Finset.sum_image hi.injOn]

theorem pure_fibre {Q : I → Place C L} (hE : IsFunctionField S E)
    (hi : Function.Injective Q) (hp : ∀ i, (Place.restrict S E (Q i)).degree = 1) :
    (∑ i, ((finrank E L - Marks.f S (Q i) : ℕ) : ℤ)) =
      (Fintype.card I : ℤ) * finrank E L - reducedDegree S (labels Q) := by
  have hh (i : I) : Marks.f S (Q i) ≤ finrank E L := by
    rw [← above_ef hE (Q i) (hp i)]
    exact Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos _ _)
  rw [labels_sum hi]
  simp only [Nat.cast_sub (hh _),Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

end

/-! ## The marked inequality for purely inseparable covers -/

variable {I : Type*} [FiniteDimensional S C] [FiniteDimensional E L]
    {x : Eˣ} {c : I → S}

open IntermediateField
variable [Fintype I] {p s : ℕ} [Fact p.Prime] [ExpChar S p] [ExpChar L p]
    [IsPurelyInseparable E L]

theorem pure_marked_le {K F : Type*} [Field K] [Field F] [Algebra K L] [Algebra F L]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hsep : ∀ y : E, IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y))
    (hs : ∀ a, powerDegree S p a = (p^a)^Fintype.card I)
    (hlabels : ∀ y : F, IsSeparable (markedField K (algebraMap E L x) c) (algebraMap F L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank F L → j ≤ h) (hn : h < Fintype.card I)
    (P : I → Place S E) (hi : Function.Injective P)
    (ho : ∀ i, 0 < (P i).ord (localCoord (x:E) c i))
    (hp : ∀ i, (P i).degree = 1) :
    (Fintype.card I : ℤ) * finrank E L ≤ markedNu S (fibre C L (labels P)) +
      (2 * finrank S⟮(x:E)⟯ E + h)*finrank E L := by
  obtain ⟨Q,hQ,hr,ht⟩ := unique_lifts hL hi
  have hp' (i : I) : (Place.restrict S E (Q i)).degree = 1 := by rw [hr i,hp]
  have ho' (i : I) : 0 < (Place.restrict S E (Q i)).ord (localCoord (x:E) c i) := by
    rw [hr i]; exact ho i
  have hu := inseparable_genus hE hL he hl hg hx hsep hs hlabels hd hn Q hQ ho' hp'
  rw [pure_fibre hE hQ hp'] at hu
  rw [ht,markedNu]
  linarith only [hu]

end AWC.Curve
