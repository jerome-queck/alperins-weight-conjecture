-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Detector

/-!
# A rank formula on conjugacy classes

Let U be minus multiplication by the sum of all nonidentity p-elements,
on the group algebra modulo commutators. Then U raised to p² projects
onto the common kernel of the traces of the projective simple modules.
The codimension of that kernel is the number of projective simples.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u

section Operator
variable {R G : Type*} [CommRing R] [Group G] [Finite G]

def classOp (d : R[G]) : Module.End R (ConjClasses G → R) :=
  classes.comp ((LinearMap.mulLeft R d).comp liftClasses)

theorem classOp_apply (d : R[G]) (v : ConjClasses G → R) :
    classOp d v = classes (d * liftClasses v) := rfl

theorem classOp_of {d : R[G]} (hd : Central d) (a : R[G]) :
    classOp d (classes a) = classes (d*a) := by
  refine factors_classes (classes.comp (LinearMap.mulLeft R d)) ?_ a
  intro b c
  change classes (d * (b*c)) = classes (d * (c*b))
  rw [← mul_assoc, hd b, mul_assoc, classes_cyclic, mul_assoc]

theorem classOp_pow {d : R[G]} (hd : Central d) (n : ℕ) (a : R[G]) :
    (classOp d ^ n) (classes a) = classes (d^n * a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, classOp_of hd, ← mul_assoc, ← pow_succ']

def U (p : ℕ) (R G : Type*) [CommRing R] [Group G] [Finite G] :
    Module.End R (ConjClasses G → R) := classOp (1 - pSum p R G)

theorem U_pow (p n : ℕ) (a : R[G]) :
    (U p R G ^ n) (classes a) = classes ((1 - pSum p R G)^n * a) :=
  classOp_pow (central_one.sub pSum_central) n a

end Operator

variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [Group G] [Finite G]

def projTr : (ConjClasses G → k) →ₗ[k] (ProjectiveClasses k G → k) :=
  LinearMap.pi fun X => (LinearMap.proj X.val).comp (traces.comp liftClasses)

theorem projTr_classes (a : k[G]) (X : ProjectiveClasses k G) :
    projTr (classes a) X = traces a X.val :=
  congrFun (factors_classes traces traces_cyclic a) X.val

variable [IsAlgClosed k]

theorem projTr_surjective : Function.Surjective (projTr (G := G) (k := k)) := by
  intro t
  obtain ⟨a, ha⟩ := traces_surjective (Function.extend (fun i : ProjectiveClasses k G => i.val) t 0)
  exact ⟨classes a, funext fun X => by
    rw [projTr_classes, ha]; exact Subtype.val_injective.extend_apply _ _ _⟩

variable [CharP k p]

omit [IsAlgClosed k] in
theorem U_projection_formula (a : k[G]) :
    (U p k G ^ (p^2)) (classes a) = classes a - classes (pSum p k G ^ (p^2) * a) := by
  let _ : CharP k[G] p := ⟨fun n => by
    rw [← map_natCast (algebraMap k k[G]) n, map_eq_zero_iff _ (algebraMap k k[G]).injective,
      CharP.cast_eq_zero_iff k p]⟩
  rw [U_pow, sub_pow_char_pow_of_commute p 2 (Commute.one_left _), one_pow, sub_mul, one_mul, map_sub]

theorem U_kills_projTr (v : ConjClasses G → k) : projTr ((U p k G ^ (p^2)) v) = 0 := by
  rw [← classes_lift v, U_projection_formula, map_sub, sub_eq_zero]
  ext X
  rw [projTr_classes, projTr_classes, traces_apply, traces_apply, map_mul (act X.val),
    map_pow (act X.val), pSum_projective _ X.property, one_pow, one_mul]

theorem U_fixes_ker (v : ConjClasses G → k) (hv : projTr v = 0) :
    (U p k G ^ (p^2)) v = v := by
  let a := liftClasses v
  have ha : classes a = v := classes_lift v
  let n := p^2 - 2
  have hn : 2 ≤ n := by
    have : 2^2 ≤ p^2 := Nat.pow_le_pow_left hp.out.two_le _
    omega
  have he : p^2 = 2+n := by omega
  have ht : traces (pSum p k G ^ n * a) = 0 := by
    ext X
    rw [traces_apply, map_mul (act X)]
    by_cases h : X ∈ ProjectiveClasses k G
    · rw [map_pow, pSum_projective X h, one_pow, one_mul, ← traces_apply,
        ← projTr_classes a ⟨X, h⟩, ha, hv]
      rfl
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
      rw [hm, pow_add, map_mul (act X), pSum_nonprojective X h, zero_mul, zero_mul, map_zero]
      rfl
  obtain ⟨b, hb⟩ := pSum_square (p := p) (k := k) (G := G)
  rw [← ha, U_projection_formula, he, pow_add, ← hb, mul_assoc, classes_transfer,
    transfer_kill p ht, mul_zero, map_zero, sub_zero]

theorem U_idempotent : IsIdempotentElem (U p k G ^ (p^2)) := by
  ext v : 1
  exact U_fixes_ker _ (U_kills_projTr v)

theorem U_range : LinearMap.range (U p k G ^ (p^2)) = LinearMap.ker projTr := by
  ext v
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  exact ⟨by rintro ⟨w,rfl⟩; exact U_kills_projTr _, fun h => ⟨v, U_fixes_ker v h⟩⟩

theorem U_rank :
    Module.finrank k (LinearMap.range (U p k G ^ (p^2))) + z k G = Nat.card (ConjClasses G) := by
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ := Fintype.ofFinite (ProjectiveClasses k G)
  have h := LinearMap.finrank_range_add_finrank_ker (projTr (k := k) (G := G))
  rw [LinearMap.range_eq_top.mpr projTr_surjective, finrank_top, Module.finrank_pi,
    Module.finrank_pi, Nat.add_comm] at h
  rw [U_range, z, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h

end AWC
