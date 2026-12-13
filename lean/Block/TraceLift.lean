module

public import AWC.Lift
public import Mathlib.RingTheory.LocalRing.Quotient

/-! # Trace of a power lifting a projection over the residue field -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Matrix

variable {I k R : Type*} [Fintype I] [DecidableEq I] [Field k] [CommRing R]
variable {p : ℕ} [CharP k p] {φ : R →+* k}

omit [CharP k p] in
theorem ker_matrix (hφ : RingHom.ker φ = Ideal.span {(p : R)}) {A : Matrix I I R}
    (hA : φ.mapMatrix A = 0) : ∃ B : Matrix I I R, A = (p : R) • B := by
  have h (i j : I) : (p : R) ∣ A i j := by
    rw [← Ideal.mem_span_singleton, ← hφ, RingHom.mem_ker]
    exact congrFun (congrFun hA i) j
  choose b hb using h
  exact ⟨Matrix.of b, by ext i j; exact hb i j⟩

theorem geom_zero {A B : Matrix I I R} (h : φ.mapMatrix A = φ.mapMatrix B) :
    φ.mapMatrix (∑ i ∈ Finset.range p, A^i * B^(p-1-i)) = 0 := by
  rw [map_sum]
  calc
    _ = ∑ _i ∈ Finset.range p, (φ.mapMatrix B)^(p-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_pow, map_pow, h, ← pow_add, Nat.add_sub_of_le
        (show i ≤ p-1 by have := Finset.mem_range.mp hi; omega)]
    _ = 0 := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul k,
        CharP.cast_eq_zero k p, zero_smul]

theorem gain (hφ : RingHom.ker φ = Ideal.span {(p : R)}) {A B : Matrix I I R}
    (h : φ.mapMatrix A = φ.mapMatrix B) (hc : Commute A B) (s : ℕ) :
    ∃ C : Matrix I I R, A^(p^s) - B^(p^s) = (p : R)^(s+1) • C := by
  induction s with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one]
    exact ker_matrix hφ (by rw [map_sub, h, sub_self])
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    have h' : φ.mapMatrix (A^(p^s)) = φ.mapMatrix (B^(p^s)) := by rw [map_pow, map_pow, h]
    obtain ⟨D, hD⟩ := ker_matrix hφ (geom_zero (p := p) h')
    refine ⟨C*D, ?_⟩
    rw [pow_succ p s, pow_mul, pow_mul, ← ((hc.pow_left _).pow_right _).mul_geom_sum₂,
      hC, hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]

variable [hp : Fact p.Prime] [IsLocalRing R]

theorem trace_of_projection (hφ : RingHom.ker φ = Ideal.span {(p : R)})
    {A : Matrix I I R} (h : IsIdempotentElem (φ.mapMatrix A)) (s : ℕ) :
    (p : R)^(s+1) ∣ (A^(p^s)).trace - ((φ.mapMatrix A).rank : R) := by
  let J := Ideal.span {(p : R)^(s+1)}
  let q := Ideal.Quotient.mk J
  have hJ : J ≤ RingHom.ker φ := by
    rw [hφ, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact dvd_pow (dvd_refl _) (Nat.succ_ne_zero s)
  let ψ : (R ⧸ J) →+* k := Ideal.Quotient.lift J φ (fun _ ha => hJ ha)
  let _ : Nontrivial (R ⧸ J) := ψ.domain_nontrivial
  let _ := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have he : φ.mapMatrix (A*A) = φ.mapMatrix A := by rw [map_mul, h.eq]
  obtain ⟨B,hB⟩ := gain hφ he ((Commute.refl A).mul_left (Commute.refl A)) s
  rw [(Commute.refl A).mul_pow] at hB
  have hi : IsIdempotentElem (q.mapMatrix (A^(p^s))) := by
    unfold IsIdempotentElem
    rw [← map_mul, ← sub_eq_zero, ← map_sub, hB]
    ext i j
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr
    exact Ideal.mem_span_singleton.mpr ⟨B i j,rfl⟩
  have ht := local_trace hi ψ
  have hr : (q.mapMatrix (A^(p^s))).map ψ = φ.mapMatrix A := by
    change φ.mapMatrix (A^(p^s)) = _
    rw [map_pow, h.pow_eq (pow_pos hp.out.pos s).ne']
  rw [hr] at ht
  rw [← Ideal.mem_span_singleton]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  change q _ = 0
  rw [map_sub, map_natCast, sub_eq_zero, ← ht]
  change q (∑ i, (A^(p^s)) i i) = ∑ i, q ((A^(p^s)) i i)
  rw [map_sum]

end AWC.Block
