-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SeparateValuations
public import AWC.InseparableGenus
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# Pole and vanishing bounds from the orbit equation

The k-th coefficient is allowed k times the pole divisor but loses the
reduced marked divisor only once. Dividing by the leading term tests
both bounds in a single order estimate.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]

section
open WeilDivisor

theorem root_order {d v w δ : ℤ} {k : ℕ} (hk : k ≠ 0)
    (hd : δ = 0 ∨ δ = 1) (hv : v < -(d-δ)) (hw : -((k:ℤ)*d-δ) ≤ w) :
    1 ≤ w + k*(-v) := by
  have hp : (1:ℤ) ≤ k := by omega
  have ht : v ≤ -(d-δ)-1 := by omega
  rcases hd with rfl | rfl <;> linarith only [hp,hw,
    mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg k)]

theorem root_filtration (D : Divisor C L) (A : Finset (Place C L)) (P : Place C L)
    {x b : L} (hx : x ≠ 0) (hv : P.ord x < -(D - ofFinset A).coeff P)
    {k : ℕ} (hk : k ≠ 0) (hb : b ∈ riemannRochSpace (k • D - ofFinset A)) :
    b * (-x⁻¹)^k ∈ P.filtration 1 := by
  classical
  by_cases hz : b = 0
  · rw [hz,zero_mul]; exact Submodule.zero_mem _
  have hh := (mem_riemannRochSpace_iff_neg_le_ord hz).mp hb P
  rw [coeff_sub] at hv
  rw [coeff_sub,coeff_nsmul] at hh
  have hp := pow_ne_zero k (neg_ne_zero.mpr (inv_ne_zero hx))
  rw [P.mem_filtration_iff_le_ord (mul_ne_zero hz hp),P.ord_mul hz hp,P.ord_pow,P.ord_neg,
    P.ord_inv]
  apply root_order hk _ hv hh
  rw [coeff_ofFinset]; split <;> simp

theorem root_space {G : Type*} [Fintype G] (D : Divisor C L) (A : Finset (Place C L))
    {z : G → L} {x : L} (hi : ∃ i, z i = x)
    (h : ∀ k ∈ lowerTerms G, sym z k ∈ riemannRochSpace (k • D - ofFinset A)) :
    x ∈ riemannRochSpace (D - ofFinset A) := by
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_riemannRochSpace_iff_neg_le_ord hx).mpr
  intro P
  by_contra! hv
  have hz : (-1 : L) ∈ P.filtration 1 := by
    rw [← sym_root z hx hi]
    exact Submodule.sum_mem _ fun k hk =>
      root_filtration D A P hx hv (Finset.mem_erase.mp hk).1 (h k hk)
  rw [P.mem_filtration_iff_le_ord (neg_ne_zero.mpr one_ne_zero),P.ord_neg,P.ord_one] at hz
  omega

end

/-! ## Pulling a pole bound with a reduced vanishing condition across a finite map -/

section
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

end

/-! ## The coefficients of a generic orbit polynomial are sections on the base -/

variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]

theorem prod_space {G : Type*} (f : G → L) (t : Finset G) (D : Divisor C L)
    (h : ∀ i, f i ∈ riemannRochSpace D) :
    (∏ i ∈ t, f i) ∈ riemannRochSpace (t.card • D) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_smul,Finset.prod_empty]
    exact one_mem_riemannRochSpace_iff.mpr le_rfl
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,succ_nsmul']
    exact mul_mem_riemannRochSpace_add (h i) ih

theorem sym_space {G : Type*} [Fintype G] (f : G → L) (D T : Divisor C L)
    (ht : 0 ≤ T) (h : ∀ i, f i ∈ riemannRochSpace (D-T)) {k : ℕ} (hk : k ≠ 0) :
    sym f k ∈ riemannRochSpace (k • D - T) := by
  have hh : T ≤ k • T := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [succ_nsmul]; exact le_add_of_nonneg_left (nsmul_nonneg ht _)
  apply Submodule.sum_mem
  intro t hmem
  have hp := prod_space f t _ h
  rw [(Finset.mem_powersetCard.mp hmem).2,smul_sub] at hp
  exact riemannRochSpace_mono (sub_le_sub_left hh _) hp

def conjugates (E : Type*) [Field E] [Algebra E L] (x : L) (g : Gal(L/E)) := g x

theorem conjugate_mem (D : Divisor S E) (A : Finset (Place S E)) {x : L}
    (h : x ∈ riemannRochSpace (pull S L D A)) (g : Gal(L/E)) :
    conjugates E x g ∈ riemannRochSpace (pull S L D A) := by
  classical
  by_cases hx : x = 0
  · simp [hx,conjugates]
  apply (mem_riemannRochSpace_iff_neg_le_ord ((map_ne_zero_iff g g.injective).mpr hx)).mpr
  intro Q
  have he := (mem_riemannRochSpace_iff_neg_le_ord hx).mp h (g.symm • Q)
  simpa only [pull,coeff_sub,coeff_ofFinset,Divisor.coeff_conorm,mem_fibre,
    Place.ramificationIdx_smul,Place.restrict_smul,Place.ord_smul,AlgEquiv.symm_symm] using he

variable [Fintype Gal(L/E)] [IsGalois E L]

theorem conjugate_exists (x : L) (k : ℕ) :
    ∃ b : E, algebraMap E L b = sym (conjugates E x) k := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (sym (conjugates E x) k)).mpr
  intro g
  let ρ : Gal(L/E) →* (L ≃+* L) :=
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' _ _ := rfl }
  exact sym_invariant ρ x k g

theorem orbit_section (hL : IsFunctionField S L)
    (D : Divisor S E) (A : Finset (Place S E)) {x : L}
    (h : x ∈ riemannRochSpace (pull S L D A)) {k : ℕ} (hk : k ≠ 0) :
    ∃ b : E, algebraMap E L b = sym (conjugates E x) k ∧
      b ∈ riemannRochSpace (k • D - ofFinset A) := by
  obtain ⟨b,hb⟩ := conjugate_exists (E := E) x k
  refine ⟨b,hb,(pull_mem hL _ _ b).mp ?_⟩
  rw [hb,pull,map_nsmul]
  exact sym_space _ _ _ (ofFinset_nonneg _) (conjugate_mem D A h) hk

end AWC.Curve
