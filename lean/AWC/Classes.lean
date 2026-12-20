-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Algebra.Group.ConjFinite
public import AWC.Definitions
public import Mathlib.LinearAlgebra.StdBasis

/-! # Conjugacy classes and the cocenter -/

@[expose] public section
noncomputable section
namespace AWC

/-!
## The p-regular part of a conjugacy class

Simultaneous extraction of the prime-to-p parts by a single exponent.
-/

section
variable {G : Type*} [Group G] {p : ℕ}

def rep (C : ConjClasses G) : G := C.exists_rep.choose

@[simp] theorem mk_rep (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  C.exists_rep.choose_spec

theorem order_congr {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    orderOf x = orderOf y := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact SemiconjBy.orderOf_eq a (mul_inv_eq_iff_eq_mul.mp ha)

theorem mk_mul_comm (x y : G) : ConjClasses.mk (x*y) = ConjClasses.mk (y*x) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨y, by rw [← mul_assoc, mul_inv_cancel_right]⟩)

abbrev Regular (p : ℕ) (G : Type*) [Group G] :=
  {C : ConjClasses G // ¬ p ∣ orderOf (rep C)}

def regularMk (x : G) (h : ¬ p ∣ orderOf x) : Regular p G :=
  ⟨ConjClasses.mk x, by rw [order_congr (mk_rep (ConjClasses.mk x))]; exact h⟩

structure Extracts (p : ℕ) (G : Type*) [Group G] (s : ℕ) : Prop where
  regular : ∀ x : G, ¬ p ∣ orderOf (x ^ (p^s))
  fixes : ∀ x : G, (¬ p ∣ orderOf x) → x ^ (p^s) = x

theorem exists_extracts (p : ℕ) [hp : Fact p.Prime] (G : Type*) [Group G] [Finite G] (b : ℕ) :
    ∃ s ≥ b, Extracts p G s := by
  let n := Nat.card G
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let a := n.factorization p
  let m := n / p^a
  have ham : p^a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : p.Coprime m := Nat.coprime_ordCompl hp.out hn
  let s := m.totient * (a+b)
  have hs : a+b ≤ s := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (Nat.ordCompl_pos p hn))
  refine ⟨s, by omega, ?_, ?_⟩
  · intro x hbad
    have hd : n ∣ p^s * m := by rw [← ham]; exact Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega : a ≤ s)) m
    have hx : (x ^ (p^s)) ^ m = 1 := by
      rw [← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans hd)
    exact (hp.out.coprime_iff_not_dvd.mp hc) (hbad.trans (orderOf_dvd_of_pow_eq_one hx))
  · intro x h
    have hd : orderOf x ∣ p^a * m := by rw [ham]; exact orderOf_dvd_natCard x
    have hm := ((hp.out.coprime_iff_not_dvd.mpr h).pow_left a).symm.dvd_of_dvd_mul_left hd
    have hmod : p^s ≡ 1 [MOD m] := by
      rw [show s = m.totient * (a+b) from rfl, pow_mul]
      simpa using (Nat.ModEq.pow_totient hc).pow (a+b)
    exact (pow_eq_pow_of_modEq hmod (orderOf_dvd_iff_pow_eq_one.mp hm)).trans (pow_one x)

end

/-!
## Coordinates on the group algebra modulo commutators

The coordinate of a class is the sum of coefficients on that class.
No averaging or division by group orders is involved.
-/

open scoped MonoidAlgebra
open MonoidAlgebra
variable {R G I V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

theorem group_ext {f g : R[G] →ₗ[R] V} (h : ∀ x, f (of R G x) = g (of R G x)) :
    f = g :=
  MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h x)

theorem cyclic_of_basis (f : R[G] →ₗ[R] V)
    (h : ∀ x y, f (of R G (x*y)) = f (of R G (y*x))) (a b : R[G]) :
    f (a*b) = f (b*a) := by
  induction a using MonoidAlgebra.induction_on with
  | add a c ha hc => rw [add_mul, mul_add, map_add, map_add, ha, hc]
  | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
  | of x =>
    induction b using MonoidAlgebra.induction_on with
    | add a c ha hc => rw [add_mul, mul_add, map_add, map_add, ha, hc]
    | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
    | of y => rw [← map_mul, ← map_mul]; exact h x y

theorem congr_of_cyclic {B : Type*} (f : R[G] → B)
    (hf : ∀ a b, f (a*b) = f (b*a)) {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    f (of R G x) = f (of R G y) := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [mul_assoc, map_mul, hf, ← map_mul, inv_mul_cancel_right]

def basisVec (R : Type*) [CommRing R] (i : I) : I → R := by
  classical
  exact Pi.single i 1

@[simp] theorem basisVec_self (i : I) : basisVec R i i = 1 := by classical exact Pi.single_eq_same _ _

theorem basisVec_ne {i j : I} (h : j ≠ i) : basisVec R i j = 0 := by classical exact Pi.single_eq_of_ne h _

def extend [Finite I] (v : I → V) : (I → R) →ₗ[R] V :=
  let _ := Fintype.ofFinite I
  (Pi.basisFun R I).constr R v

theorem extend_apply [Fintype I] (v : I → V) (c : I → R) :
    extend v c = ∑ i, c i • v i := by
  unfold extend
  simp only [Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

@[simp] theorem extend_basisVec [Finite I] (v : I → V) (i : I) :
    extend v (basisVec R i) = v i := by
  classical
  let _ := Fintype.ofFinite I
  simpa only [extend, basisVec, Pi.basisFun_apply] using (Pi.basisFun R I).constr_basis R v i

theorem pi_expansion [Fintype I] (c : I → R) : (∑ i, c i • basisVec R i) = c := by
  classical
  simpa only [basisVec, Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun R I).sum_repr c

theorem pi_ext [Finite I] {f g : (I → R) →ₗ[R] V}
    (h : ∀ i, f (basisVec R i) = g (basisVec R i)) : f = g := by
  classical
  let _ := Fintype.ofFinite I
  exact (Pi.basisFun R I).ext fun i => by rw [Pi.basisFun_apply]; exact h i

variable [Finite G]

def coordinates : R[G] →ₗ[R] (G → R) where
  toFun a x := a.coeff x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Finite G] in
theorem coords_basis (x : G) : coordinates (of R G x) = basisVec R x := by
  classical
  ext y
  change (of R G x).coeff y = _
  by_cases hy : y = x
  · subst y; simp [of_apply]
  · simp [of_apply, basisVec_ne hy, Ne.symm hy]

def classes : R[G] →ₗ[R] (ConjClasses G → R) :=
  (extend (fun x => basisVec R (ConjClasses.mk x))).comp coordinates

@[simp] theorem classes_of (x : G) :
    classes (of R G x) = basisVec R (ConjClasses.mk x) := by
  rw [classes, LinearMap.comp_apply, coords_basis, extend_basisVec]

theorem classes_cyclic (a b : R[G]) : classes (a*b) = classes (b*a) :=
  cyclic_of_basis _ (fun x y => by rw [classes_of, classes_of, mk_mul_comm]) a b

def liftClasses : (ConjClasses G → R) →ₗ[R] R[G] := extend (fun c => of R G (rep c))

@[simp] theorem classes_lift (v : ConjClasses G → R) : classes (liftClasses v) = v := by
  have h : (classes (R := R) (G := G)).comp liftClasses = LinearMap.id :=
    pi_ext fun i => by rw [LinearMap.comp_apply, liftClasses, extend_basisVec, classes_of, mk_rep]; rfl
  exact LinearMap.congr_fun h v

theorem factors_classes (f : R[G] →ₗ[R] V) (hf : ∀ a b, f (a*b) = f (b*a)) (a : R[G]) :
    f (liftClasses (classes a)) = f a := by
  have h : f.comp (liftClasses.comp classes) = f := by
    apply group_ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, classes_of, liftClasses, extend_basisVec]
    exact congr_of_cyclic f hf (mk_rep _)
  exact LinearMap.congr_fun h a

end AWC
