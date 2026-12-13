module

public import AWC.PullBounds
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-! # The coefficients of a generic orbit polynomial are sections on the base -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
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
