module

public import AWC.OrdinaryMatrix
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Counting ordinary defect-zero irreducibles by modular projective simples -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type u} [Field F] [IsAlgClosed F] [CharZero F]

/-- Ordinary irreducible classes whose character degree has the full p-part of |G|. -/
abbrev DefectZero (p : ℕ) (F G : Type u) [Field F] [Group G] :=
  {i : SimpleClass F G // ¬ p ∣ index i}

theorem defect_iff (p : ℕ) [hp : Fact p.Prime] (i : SimpleClass F G) :
    ¬p ∣ index i ↔ multiplicity p (degree i) = multiplicity p (Nat.card G) := by
  have hn : index i ≠ 0 := by
    intro h
    have he := index_mul i
    rw [h,zero_mul] at he
    exact Nat.card_pos.ne' he.symm
  rw [← index_mul i,Nat.multiplicity_mul hn (degree_pos i).ne']
  have h : multiplicity p (index i) = 0 ↔ ¬ p ∣ index i := by
    simp [Nat.multiplicity_eq_zero_iff,hp.out.ne_one,hn]
  rw [← h]
  omega

variable [CharP k p]

omit hp in
theorem trailing_prod {ι : Type*} (t : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, (X - C ((t i : k)^2))).natTrailingDegree = (s.filter fun i => p ∣ t i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,natTrailingDegree_mul (X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun j _ => X_sub_C_ne_zero _),ih,Finset.filter_insert]
    by_cases h : p ∣ t i
    · rw [ite_eq_left h,Finset.card_insert_of_notMem (fun he => hi (Finset.mem_filter.mp he).1),
        (CharP.cast_eq_zero_iff k p _).mpr h]
      simp [Nat.add_comm]
    rw [ite_eq_right h,natTrailingDegree_eq_zero_of_constantCoeff_ne_zero,zero_add]
    rw [constantCoeff_apply,Polynomial.coeff_sub,coeff_X_zero,coeff_C,ite_eq_left rfl,zero_sub,neg_ne_zero]
    exact pow_ne_zero _ ((CharP.cast_eq_zero_iff k p _).not.mpr h)

variable [IsAlgClosed k]

theorem count (p : ℕ) [Fact p.Prime] (k F G : Type u)
    [Field k] [CharP k p] [IsAlgClosed k] [Field F] [CharZero F] [IsAlgClosed F]
    [Group G] [Finite G] :
    z k G = Nat.card (DefectZero p F G) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ := Fintype.ofFinite (SimpleClass F G)
  have h := comm_rank (p:=p) (k:=k) (G:=G)
  rw [← charpoly_red,charpoly_int (k:=F),← simple_card F G] at h
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    _root_.map_pow (Int.castRingHom k),_root_.map_natCast (Int.castRingHom k)] at h
  rw [trailing_prod (p:=p),Nat.card_eq_fintype_card] at h
  rw [DefectZero,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact Nat.add_left_cancel (h.trans (Finset.card_filter_add_card_filter_not
    (s:=Finset.univ) (fun i : SimpleClass F G => p ∣ index i)).symm)

end AWC.Ordinary
