module

public import AWC.Regular
public import Mathlib.Algebra.Group.ConjFinite
public import AWC.Definitions

/-!
# Coordinates on the group algebra modulo commutators

The coordinate of a class is the sum of coefficients on that class.
No averaging or division by group orders is involved.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
variable {R G I V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

theorem on_basis {motive : R[G] → Prop} (a : R[G])
    (z : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : R) x, motive x → motive (r • x))
    (basis : ∀ g, motive (of R G g)) : motive a := by
  refine induction_linear a z add fun g r => ?_
  simpa only [of_apply, smul_single, smul_eq_mul, mul_one] using smul r _ (basis g)

theorem group_ext {f g : R[G] →ₗ[R] V} (h : ∀ x, f (of R G x) = g (of R G x)) :
    f = g := by
  apply LinearMap.ext
  intro a
  induction a using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]
  | basis x => exact h x

theorem cyclic_of_basis (f : R[G] →ₗ[R] V)
    (h : ∀ x y, f (of R G (x*y)) = f (of R G (y*x))) (a b : R[G]) :
    f (a*b) = f (b*a) := by
  induction a using on_basis with
  | z => simp
  | add a c ha hc => rw [add_mul, mul_add, map_add, map_add, ha, hc]
  | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
  | basis x =>
    induction b using on_basis with
    | z => simp
    | add a c ha hc => rw [add_mul, mul_add, map_add, map_add, ha, hc]
    | smul r a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
    | basis y => rw [← map_mul, ← map_mul]; exact h x y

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

def extend [Finite I] (v : I → V) : (I → R) →ₗ[R] V := by
  let _ := Fintype.ofFinite I
  exact
    { toFun := fun c => ∑ i, c i • v i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul] }

theorem extend_apply [Fintype I] (v : I → V) (c : I → R) :
    extend v c = ∑ i, c i • v i := by
  unfold extend
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

@[simp] theorem extend_basisVec [Finite I] (v : I → V) (i : I) :
    extend v (basisVec R i) = v i := by
  let _ := Fintype.ofFinite I
  rw [extend_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), basisVec_self, one_smul]
  intro j _ hj
  rw [basisVec_ne hj, zero_smul]

theorem pi_expansion [Fintype I] (c : I → R) : (∑ i, c i • basisVec R i) = c := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    rw [Pi.smul_apply, basisVec_ne (Ne.symm hj), smul_zero]

theorem pi_ext [Finite I] {f g : (I → R) →ₗ[R] V}
    (h : ∀ i, f (basisVec R i) = g (basisVec R i)) : f = g := by
  let _ := Fintype.ofFinite I
  apply LinearMap.ext
  intro c
  rw [← pi_expansion c, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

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
