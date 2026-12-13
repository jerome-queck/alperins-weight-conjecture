module

public import AWC.RRPowers
public import AWC.RRSize
public import AWC.LabelSelection

/-! # Marks and the pole divisor of a coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {I J : Type*} {p s : ℕ} {x : Lˣ} {c : I → S}


structure Marks (C : Type*) [Field C] [Algebra C L] (x : Lˣ) (c : I → S) where
  P : I → Place C L
  distinct : Function.Injective P
  r : I → ℕ
  pos : ∀ i, 0 < r i
  ord : ∀ i, (r i : ℤ) ≤ (P i).ord (localCoord (x:L) c i)

namespace Marks
variable (M : Marks C x c)

omit [Algebra S C] [IsScalarTower S C L] in
theorem nonzero (M : Marks C x c) (i : I) : localCoord (x:L) c i ≠ 0 := by
  intro he
  have hm := M.ord i
  rw [he,Place.ord_zero] at hm
  have := M.pos i
  omega

theorem outside (M : Marks C x c) (hf : IsFunctionField C L) (i : I) :
    (Divisor.poles hf x).coeff (M.P i) = 0 := by
  have hu := (M.P i).mem_integers_iff_ord_nonneg.mpr
    ((Int.natCast_nonneg _).trans (M.ord i))
  have hc : algebraMap S L (c i) ∈ (M.P i).integers := by
    rw [IsScalarTower.algebraMap_apply S C L]
    exact (M.P i).algebraMap_mem_integers _
  have hx : (x : L) ∈ (M.P i).integers := by simpa [localCoord] using add_mem hu hc
  rw [Divisor.coeff_poles,max_eq_right (neg_nonpos.mpr
    ((M.P i).mem_integers_iff_ord_nonneg.mp hx))]

theorem local_mem (hf : IsFunctionField C L) (x : Lˣ) (c : I → S) (i : I) :
    localCoord (x:L) c i ∈ riemannRochSpace (Divisor.poles hf x) := by
  have hx : (x : L) ∈ riemannRochSpace (Divisor.poles hf x) := by
    apply (mem_riemannRochSpace_iff_neg_le_ord x.ne_zero).mpr
    intro P
    rw [Divisor.coeff_poles]
    omega
  apply Submodule.sub_mem _ hx
  rw [IsScalarTower.algebraMap_apply S C L, ← mul_one (algebraMap C L _),← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (one_mem_riemannRochSpace_iff.mpr (Divisor.poles_nonneg hf x))

theorem term (M : Marks C x c) (hf : IsFunctionField C L) (i : I)
    {Q a N : ℕ} (hq : 0 < Q) (ha : a ≤ Q) (b : S) {y : L}
    (hy : y ∈ sections S (grow (N • Divisor.poles hf x) (M.P i) (a*M.r i/Q))) :
    y ^ Q * (algebraMap S L b * localCoord (x:L) c i ^ a) ∈
      sections S (((N+1)*Q) • Divisor.poles hf x) := by
  rw [mul_left_comm,← Algebra.smul_def]
  apply Submodule.smul_mem
  exact power_mul_rr (P := M.P i) (N := N) hq ha
    (fun R => by rw [Divisor.coeff_poles]; exact le_max_right _ _)
    (M.outside hf i) hy (local_mem hf x c i) (M.nonzero i) (M.ord i)

end Marks
end AWC.Curve
