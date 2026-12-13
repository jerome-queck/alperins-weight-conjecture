module

public import Block.Moment
public import Block.Root
public import Block.TraceLift

/-! # Reduction of a weighted transition matrix -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
open Matrix Module
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {R : Type*} [CommRing R] {φ : R →+* k} {d : R[G]} {a : k[G]}

def Reduces (φ : R →+* k) (d : R[G]) (a : k[G]) := ∀ x, φ (d.coeff x) = a.coeff x

theorem Reduces.cut (h : Reduces φ d a) (H : Subgroup G) :
    Reduces φ (Block.cut H d) (Block.cut H a) := by
  intro x
  rw [cut_coeff,cut_coeff,h x.val]

theorem step [Fintype G] {S : Type*} [CommRing S] {b : S[G]} (hb : Central b) (y : G) :
    classOp b (basisVec S (ConjClasses.mk y)) =
      ∑ x : G, b.coeff x • basisVec S (ConjClasses.mk (x*y)) := by
  rw [← classes_of,classOp_of hb]
  conv => lhs; rw [← expansion b,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [smul_mul_assoc,← map_mul,map_smul,classes_of]

theorem map_mat [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (hd : Central d) (ha : Central a) (he : Reduces φ d a) :
    φ.mapMatrix (LinearMap.toMatrixAlgEquiv' (classOp d)) =
      LinearMap.toMatrixAlgEquiv' (classOp a) := by
  let _ := Fintype.ofFinite G
  ext i j
  obtain ⟨y,rfl⟩ := j.exists_rep
  change φ (LinearMap.toMatrixAlgEquiv' _ i (ConjClasses.mk y)) = _
  rw [mat_apply,mat_apply,step hd,step ha,Finset.sum_apply,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul φ,he x]
  by_cases hi : i = ConjClasses.mk (x*y)
  · rw [hi,basisVec_self,basisVec_self,map_one]
  rw [basisVec_ne hi,basisVec_ne hi,map_zero]

variable [hp : Fact p.Prime] [CharP k p] [IsLocalRing R]

theorem moment_rank (hφ : RingHom.ker φ = Ideal.span {(p : R)})
    (hd : Central d) (ha : Central a) (he : Reduces φ d a) (j s : ℕ)
    (hi : IsIdempotentElem (classOp a ^ (p^j))) :
    (p : R)^(s+1) ∣ moment (p^(j+s)) d -
      (Nat.card G : R) * (finrank k (LinearMap.range (classOp a ^ (p^j))) : R) := by
  let _ := Fintype.ofFinite (ConjClasses G)
  let A := LinearMap.toMatrixAlgEquiv' (classOp d) ^ (p^j)
  have hA : φ.mapMatrix A = LinearMap.toMatrixAlgEquiv' (classOp a ^ (p^j)) := by
    unfold A
    rw [map_pow,map_mat hd ha he,map_pow]
  have hi' : IsIdempotentElem (φ.mapMatrix A) := by
    rw [hA,IsIdempotentElem,← map_mul,hi.eq]
  have hr : (φ.mapMatrix A).rank = finrank k (LinearMap.range (classOp a ^ (p^j))) := by
    rw [hA,Matrix.rank,← Matrix.toLin'_apply']
    have hf : Matrix.toLin' (LinearMap.toMatrixAlgEquiv' (classOp a ^ (p^j))) =
        classOp a ^ (p^j) := Matrix.toLin'_toMatrix' _
    rw [hf]
  rw [moment_trace _ hd,pow_add p j s,pow_mul,← hr,← mul_sub]
  exact dvd_mul_of_dvd_right (trace_of_projection hφ hi' s) _

end AWC.Block
