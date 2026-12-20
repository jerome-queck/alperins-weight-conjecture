-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Cocenter
public import AWC.Transfer

/-! # Moments on conjugacy classes -/

@[expose] public section
noncomputable section
namespace AWC

/-! ## Change of coefficients for multiplication on conjugacy classes -/

section
section
open MonoidAlgebra
open scoped MonoidAlgebra
variable {G R S : Type*} [CommRing R] [CommRing S] [Group G] [Finite G]

theorem classes_map (φ : R →+* S) (d : R[G]) (i : ConjClasses G) :
    φ (classes d i) = classes (mapRingHom G φ d) i := by
  let _ := Fintype.ofFinite G
  simp only [classes, LinearMap.comp_apply, extend_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  change φ (d.coeff g) * _ = (mapRingHom G φ d).coeff g * _
  rw [coeff_mapRingHom]
  by_cases h : i = ConjClasses.mk g
  · rw [h, basisVec_self, basisVec_self, map_one]
  rw [basisVec_ne h, basisVec_ne h, map_zero]

omit [Finite G] in
theorem mat_apply [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (f : Module.End R (ConjClasses G → R)) (i j : ConjClasses G) :
    LinearMap.toMatrixAlgEquiv' f i j = f (basisVec R j) i := by
  have h : Pi.single j (1 : R) = basisVec R j := by
    ext a
    by_cases ha : a = j
    · subst a; rw [Pi.single_eq_same, basisVec_self]
    rw [Pi.single_eq_of_ne ha, basisVec_ne ha]
  rw [LinearMap.toMatrixAlgEquiv'_apply, h]

theorem map_mat [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (φ : R →+* S) (d : R[G]) :
    φ.mapMatrix (LinearMap.toMatrixAlgEquiv' (classOp d)) =
      LinearMap.toMatrixAlgEquiv' (classOp (mapRingHom G φ d)) := by
  ext i j
  change φ (LinearMap.toMatrixAlgEquiv' (classOp d) i j) = _
  rw [mat_apply, mat_apply, classOp_apply, classOp_apply, liftClasses, extend_basisVec,
    liftClasses, extend_basisVec, classes_map, map_mul, of_apply, mapRingHom_single, map_one]
  rfl

end

/-!
## Weighted counts of ordered tuples

Taking the trace counts the two handle entries. Giving each allowed
letter weight one recovers the number of tuples, before generation.
-/

open scoped MonoidAlgebra Classical
open MonoidAlgebra

variable {r : ℕ}
theorem finite_word_expansion {A : Type*} [Semiring A] (I : Fin r → Type*) [∀ i, Fintype (I i)]
    (f : ∀ i, I i → A) :
    (List.ofFn (fun i => ∑ x, f i x)).prod =
      ∑ x : ∀ i, I i, (List.ofFn fun i => f i (x i)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => I i.succ) (fun i => f i.succ),
      Finset.sum_mul,← (Fin.consEquiv I).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply]
    simp only [Fin.cons_zero,Fin.cons_succ]

variable {G : Type*} [Group G] {L : G → Prop}

theorem sum_count {X : Type*} [Fintype X] (P : X → Prop) :
    (Nat.card {x : X // P x} : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

/-- Ordered tuples with two handles, before imposing generation. -/
def labelCount (L : G → Prop) (n : ℕ) :=
  Nat.card {d : G × G × List.Vector (Subtype L) n //
    (d.2.2.val.map Subtype.val).prod * d.1 = d.2.1 * d.1 * d.2.1⁻¹}

variable [Finite G]

def indicator (L : G → Prop) : ℤ[G] :=
  fromCoeffs fun x => if L x then 1 else 0

omit [Group G] in
theorem indicator_supported (x : G) (hx : ¬ L x) : (indicator L).coeff x = 0 := by
  rw [indicator, coeff_fromCoeffs, ite_eq_right hx]

theorem indicator_sum (L : G → Prop) [Fintype G] :
    indicator L = ∑ x : Subtype L, of ℤ G x.val := by
  conv => lhs; rw [← expansion (indicator L)]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro x hx
    rw [indicator_supported x (fun h => hx ⟨⟨x, h⟩, rfl⟩), zero_smul]
  intro x
  rw [indicator, coeff_fromCoeffs, ite_eq_left x.property, one_smul]

section
variable {R : Type*} [CommRing R]

/-- The genus-one sum with group-algebra weight d at each of the n marks. -/
def moment (n : ℕ) (d : R[G]) : R :=
  letI := Fintype.ofFinite G
  ∑ x : G, ∑ y : G, (d ^ n).coeff (y*x*y⁻¹*x⁻¹)

theorem moment_sum (n : ℕ) (d : R[G]) [Fintype G] :
    moment n d = ∑ x : G, ∑ y : G, (d ^ n).coeff (y*x*y⁻¹*x⁻¹) := by
  unfold moment
  apply Finset.sum_congr (by ext; simp)
  intro x _
  apply Finset.sum_congr (by ext; simp)
  exact fun _ _ => rfl

theorem moment_trace [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (n : ℕ) {d : R[G]} (hd : Central d) :
    moment n d = (Nat.card G : R) * (LinearMap.toMatrixAlgEquiv' (classOp d) ^ n).trace := by
  let _ := Fintype.ofFinite G
  rw [moment_sum,← map_pow,Matrix.trace,weighted_classes]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = (centSize x : R) * LinearMap.toMatrixAlgEquiv' _ (ConjClasses.mk x) _
  rw [mat_apply,← classes_of,classOp_pow hd,← transfer_coeff,coeff_transfer_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [of_apply,coeff_mul_single_apply,mul_one]

end

theorem moment_indicator (L : G → Prop) (n : ℕ) :
    moment n (indicator L) = (labelCount L n : ℤ) := by
  let _ := Fintype.ofFinite G
  have hw : indicator L ^ n =
      ∑ w : List.Vector (Subtype L) n, of ℤ G (w.val.map Subtype.val).prod := by
    rw [indicator_sum, ← List.prod_replicate, ← List.ofFn_const,
      finite_word_expansion (fun _ => Subtype L) (fun _ x => of ℤ G x.val)]
    refine Fintype.sum_equiv (Equiv.vectorEquivFin _ n).symm _ _ fun w => ?_
    change _ = of ℤ G ((List.Vector.ofFn w).toList.map Subtype.val).prod
    rw [List.Vector.toList_ofFn, map_list_prod, List.map_ofFn, List.map_ofFn]
    rfl
  rw [moment_sum, hw, labelCount, sum_count, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [of_apply, coeff_single, Finsupp.single_apply, mul_inv_eq_iff_eq_mul]
  exact if_congr eq_comm rfl rfl

end

/-! ## Finite products of sums and sums over fibers -/

open Function MonoidAlgebra
open scoped MonoidAlgebra Classical

variable {r : ℕ}

variable {R : Type*} [CommRing R] {X Y : Type*} [Finite X] [Finite Y]

def tally (f : X → R) : R :=
  letI := Fintype.ofFinite X
  ∑ x, f x

theorem tally_sum [Fintype X] (f : X → R) : tally f = ∑ x, f x := by
  unfold tally
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem tally_equiv (e : X ≃ Y) (f : X → R) (g : Y → R) (h : ∀ x, f x = g (e x)) :
    tally f = tally g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [tally_sum,tally_sum]
  exact Fintype.sum_equiv e _ _ h

theorem tally_subtype (P : X → Prop) (f : X → R) :
    tally (fun x : Subtype P => f x.val) = tally (fun x => if P x then f x else 0) := by
  let _ := Fintype.ofFinite X
  rw [tally_sum,tally_sum]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · exact fun x h => ite_eq_right fun hx => h ⟨⟨x,hx⟩,rfl⟩
  exact fun x => (ite_eq_left x.property).symm

theorem tally_prod (f : Y → R) :
    tally (fun x : X × Y => f x.2) = Nat.card X * tally f := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [tally_sum,tally_sum,Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.card_eq_fintype_card]

section
variable {X Y : Type*} {R : Type*} [Finite X] [Fintype Y] [PartialOrder Y] [CommRing R]

theorem tally_by_image (P : X → Prop) (im : X → Y) (v : X → R) (H : Y) :
    tally (fun x : {x // P x ∧ im x ≤ H} => v x.val) =
      ∑ J, if J ≤ H then tally (fun x : {x // P x ∧ im x = J} => v x.val) else 0 := by
  let _ := Fintype.ofFinite X
  simp_rw [tally_subtype (f:=v),tally_sum]
  rw [← Finset.sum_filter,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P x
  · simp only [h,true_and]
    rw [Finset.sum_ite_eq]
    simp
  simp [h]

end

variable {G : Type*} [Group G]

theorem prod_single (g : Fin r → G) (f : Fin r → R) :
    (List.ofFn (fun i => single (g i) (f i))).prod =
      single (List.ofFn g).prod (∏ i, f i) := by
  induction r with
  | zero => simp [one_def]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,
      Fin.prod_univ_succ f,ih (fun i => g i.succ) (fun i => f i.succ),single_mul_single]

end AWC
