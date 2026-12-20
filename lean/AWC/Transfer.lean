-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Classes

/-!
# The transfer to the center

The sum of the conjugates of an algebra element has at a group element x
the product of the centralizer order and the class coordinate at x.
-/

@[expose] public section
noncomputable section
namespace AWC

section
open scoped MonoidAlgebra
open MonoidAlgebra
variable {R G : Type*} [CommRing R] [Group G]

def centSize (x : G) := Nat.card (Subgroup.centralizer ({x} : Set G))

theorem Central.mul {a b : R[G]} (ha : Central a) (hb : Central b) : Central (a*b) :=
  fun c => by rw [mul_assoc, hb c, ← mul_assoc, ha c, mul_assoc]

theorem Central.pow {a : R[G]} (ha : Central a) (n : ℕ) : Central (a^n) :=
  fun b => (show Commute a b from ha b).pow_left n |>.eq

theorem Central.sub {a b : R[G]} (ha : Central a) (hb : Central b) : Central (a-b) :=
  fun c => by rw [sub_mul, mul_sub, ha, hb]

theorem central_one : Central (1 : R[G]) := fun _ => by rw [one_mul, mul_one]

theorem Central.conj {a : R[G]} (ha : Central a) (g : G) :
    of R G g * a * of R G g⁻¹ = a := by
  rw [← ha, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem Central.coeff {a : R[G]} (ha : Central a) {x y : G}
    (h : ConjClasses.mk x = ConjClasses.mk y) : a.coeff x = a.coeff y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have he := congrArg (fun b : R[G] => b.coeff (g*x*g⁻¹)) (ha.conj g)
  simpa only [of_apply, coeff_mul_single_apply, coeff_single_mul_apply, inv_inv,
    inv_mul_cancel_right, inv_mul_cancel_left, mul_one, one_mul] using he

theorem central_of_coeff {a : R[G]}
    (ha : ∀ x y : G, ConjClasses.mk x = ConjClasses.mk y → a.coeff x = a.coeff y) :
    Central a := by
  intro b
  induction b using MonoidAlgebra.induction_on with
  | add b c hb hc => rw [mul_add, add_mul, hb, hc]
  | smul r b hb => rw [mul_smul_comm, smul_mul_assoc, hb]
  | of g =>
    ext x
    rw [of_apply, coeff_mul_single_apply, coeff_single_mul_apply, mul_one, one_mul]
    exact ha _ _ (mk_mul_comm _ _)

variable [Finite G]

def transfer : R[G] →ₗ[R] R[G] := by
  let _ := Fintype.ofFinite G
  exact
    { toFun := fun a => ∑ g : G, of R G g * a * of R G g⁻¹
      map_add' := fun a b => by simp only [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }

theorem transfer_apply [Fintype G] (a : R[G]) :
    transfer a = ∑ g : G, of R G g * a * of R G g⁻¹ := by
  unfold transfer
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem transfer_cyclic (a b : R[G]) : transfer (a*b) = transfer (b*a) := by
  let _ := Fintype.ofFinite G
  refine cyclic_of_basis _ (fun x y => ?_) _ _
  rw [transfer_apply, transfer_apply]
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g => ?_
  simp only [Equiv.coe_mulRight, ← map_mul]
  congr 1
  group

theorem transfer_central (a : R[G]) : Central (transfer a) := by
  let _ := Fintype.ofFinite G
  intro b
  induction b using MonoidAlgebra.induction_on with
  | add b c hb hc => rw [mul_add, add_mul, hb, hc]
  | smul r b hb => rw [mul_smul_comm, smul_mul_assoc, hb]
  | of h =>
    rw [transfer_apply, Finset.sum_mul, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, mul_inv_rev, map_mul, map_mul]
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, mul_one]
    rw [map_mul, mul_assoc]

theorem transfer_mul {a : R[G]} (ha : Central a) (b : R[G]) :
    transfer (a*b) = a * transfer b := by
  let _ := Fintype.ofFinite G
  rw [transfer_apply, transfer_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [← mul_assoc, ← ha, mul_assoc, mul_assoc, mul_assoc]

theorem transfer_diag (x : G) : (transfer (of R G x)).coeff x = (centSize x : R) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup.centralizer ({x} : Set G))
  rw [transfer_apply, coeff_sum, _root_.sum_apply]
  calc
    _ = ∑ g : G, if g ∈ Subgroup.centralizer ({x} : Set G) then (1 : R) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← map_mul, ← map_mul, of_apply, coeff_single, Finsupp.single_apply]
      simp only [eq_mul_inv_iff_mul_eq, Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
      exact if_congr eq_comm rfl rfl
    _ = _ := by
      rw [Finset.sum_boole, centSize, Nat.card_eq_fintype_card,
        ← Fintype.card_subtype (fun g => g ∈ Subgroup.centralizer ({x} : Set G))]

theorem transfer_coeff (a : R[G]) (x : G) :
    (transfer a).coeff x = (centSize x : R) * classes a (ConjClasses.mk x) := by
  classical
  let _ := Fintype.ofFinite G
  induction a using MonoidAlgebra.induction_on with
  | add a b ha hb =>
    simp only [map_add, coeff_add, _root_.add_apply, Pi.add_apply, ha, hb, mul_add]
  | smul r a ha =>
    rw [map_smul, coeff_smul_apply, ha, map_smul, Pi.smul_apply, mul_smul_comm]
  | of y =>
    rw [classes_of]
    by_cases h : ConjClasses.mk x = ConjClasses.mk y
    · rw [← h, basisVec_self, mul_one, ← congr_of_cyclic transfer transfer_cyclic h, transfer_diag]
    rw [basisVec_ne h, mul_zero, transfer_apply, coeff_sum, _root_.sum_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← map_mul, ← map_mul, of_apply, coeff_single, Finsupp.single_apply]
    exact ite_eq_right (fun he => Ne.symm h (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨g, he.symm⟩)))

theorem centSize_eq {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    centSize x = centSize y := by
  have e := (transfer_central (of ℤ G y)).coeff h
  rw [transfer_coeff, classes_of, h, basisVec_self, mul_one, transfer_diag] at e
  exact_mod_cast e

end

/-! ## The class equation with coefficients in a commutative ring -/

open MonoidAlgebra
open scoped MonoidAlgebra
variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

theorem expansion (d : R[G]) :
    ∑ x : G, d.coeff x • of R G x = d := by
  simp only [of_apply,smul_single,smul_eq_mul,mul_one]
  rw [← Finsupp.sum_fintype _ _ (fun g => single_zero g),sum_coeff_single]

theorem coeff_transfer_sum (a : R[G]) (x : G) :
    (transfer a).coeff x = ∑ y : G, a.coeff (y*x*y⁻¹) := by
  rw [transfer_apply, coeff_sum, _root_.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun y => ?_
  rw [Equiv.inv_apply, of_apply, of_apply, coeff_mul_single_apply, coeff_single_mul_apply,
    inv_inv, mul_one, one_mul, mul_assoc]

theorem sum_transfer_of (x : G) :
    ∑ y : G, (transfer (of R G x)).coeff y = (Nat.card G : R) := by
  classical
  simp only [transfer_apply, coeff_sum, _root_.sum_apply, of_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply, Nat.card_eq_fintype_card]

theorem weighted_classes [Fintype (ConjClasses G)] (v : ConjClasses G → R) :
    (Nat.card G : R) * ∑ i, v i = ∑ x : G, (centSize x : R) * v (ConjClasses.mk x) := by
  symm
  calc
    _ = ∑ x : G, (transfer (liftClasses v)).coeff x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [transfer_coeff, classes_lift]
    _ = _ := by
      rw [liftClasses, extend_apply, map_sum]
      simp only [map_smul, coeff_sum, _root_.sum_apply, coeff_smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, sum_transfer_of (R:=R), mul_comm]

theorem centSize_sum (x : G) [DecidablePred (fun y : G => Commute y x)] :
    (centSize x : R) = ∑ y : G, if Commute y x then (1 : R) else 0 := by
  classical
  rw [← transfer_diag (R:=R), coeff_transfer_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [of_apply, coeff_single, Finsupp.single_apply]
  have he : y*x*y⁻¹ = x ↔ Commute y x := mul_inv_eq_iff_eq_mul
  simp only [he]

end AWC
