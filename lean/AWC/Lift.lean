module

public import AWC.Split
public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Lifting the trace calculation through prime powers

For commuting integral matrices congruent modulo p, passage to p-th powers
gains a factor of p. Applying this to A² and A lifts an idempotent modulo p
to an idempotent modulo p^(s+1), namely A^(p^s).
-/

@[expose] public section
noncomputable section
namespace AWC
open Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] {p : ℕ} [CharP k p]

abbrev red (R : Type*) [CommRing R] : Matrix I I ℤ →+* Matrix I I R :=
  (Int.castRingHom R).mapMatrix

theorem red_zero_iff {A : Matrix I I ℤ} :
    red k A = 0 ↔ ∃ B : Matrix I I ℤ, A = (p : ℤ) • B := by
  constructor
  · intro h
    have hd (i j : I) : (p : ℤ) ∣ A i j :=
      (CharP.intCast_eq_zero_iff k p _).mp (congrFun (congrFun h i) j)
    choose b hb using hd
    exact ⟨Matrix.of b, by ext i j; exact hb i j⟩
  · rintro ⟨B, rfl⟩
    ext i j
    exact (CharP.intCast_eq_zero_iff k p _).mpr ⟨B i j, rfl⟩

theorem red_geom {A B : Matrix I I ℤ} (h : red k A = red k B) :
    red k (∑ i ∈ Finset.range p, A^i * B^(p-1-i)) = 0 := by
  rw [map_sum]
  calc
    _ = ∑ _i ∈ Finset.range p, (red k B)^(p-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_pow, map_pow, h, ← pow_add, Nat.add_sub_of_le
        (show i ≤ p-1 by have := Finset.mem_range.mp hi; omega)]
    _ = 0 := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul k,
        CharP.cast_eq_zero k p, zero_smul]

theorem commuting_lift {A B : Matrix I I ℤ} (h : red k A = red k B) (hc : Commute A B) (s : ℕ) :
    ∃ C : Matrix I I ℤ, A^(p^s) - B^(p^s) = (p : ℤ)^(s+1) • C := by
  induction s with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one]
    exact (red_zero_iff (k := k) (A := A-B)).mp (by rw [map_sub, h, sub_self])
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    have h' : red k (A^(p^s)) = red k (B^(p^s)) := by rw [map_pow, map_pow, h]
    obtain ⟨D, hD⟩ := (red_zero_iff (k := k) (p := p)).mp (red_geom (p := p) h')
    refine ⟨C*D, ?_⟩
    rw [pow_succ p s, pow_mul, pow_mul, ← ((hc.pow_left _).pow_right _).mul_geom_sum₂,
      hC, hD, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]

variable [hp : Fact p.Prime]

omit hp in
theorem lifted_idempotent {A : Matrix I I ℤ} (h : IsIdempotentElem (red k A)) (s : ℕ) :
    IsIdempotentElem (red (ZMod (p^(s+1))) (A^(p^s))) := by
  have he : red k (A*A) = red k A := by rw [map_mul, h.eq]
  obtain ⟨B, hB⟩ := commuting_lift (p := p) he ((Commute.refl A).mul_left (Commute.refl A)) s
  rw [(Commute.refl A).mul_pow] at hB
  unfold IsIdempotentElem
  rw [← map_mul, ← sub_eq_zero, ← map_sub, hB]
  ext i j
  exact (CharP.intCast_eq_zero_iff (ZMod (p^(s+1))) (p^(s+1)) _).mpr
    ⟨B i j, by rw [Nat.cast_pow]; rfl⟩

theorem trace_lift {A : Matrix I I ℤ} (h : IsIdempotentElem (red k A)) (s : ℕ) :
    (p : ℤ)^(s+1) ∣ (A^(p^s)).trace - ((red k A).rank : ℤ) := by
  let R := ZMod (p^(s+1))
  let φ : R →+* k := ZMod.castHom (dvd_pow (dvd_refl p) (Nat.succ_ne_zero s)) k
  have he := local_trace (lifted_idempotent (p := p) h s) φ
  have hr : (red R (A^(p^s))).map φ = red k A := by
    have hm (M : Matrix I I ℤ) : (red R M).map φ = red k M := by
      ext i j
      change φ ((M i j : ℤ) : R) = (M i j : k)
      rw [map_intCast]
    rw [hm, map_pow, h.pow_eq (pow_pos hp.out.pos s).ne']
  rw [hr] at he
  rw [← Nat.cast_pow, ← CharP.intCast_eq_zero_iff R (p^(s+1)), Int.cast_sub,
    Int.cast_natCast, sub_eq_zero, ← he]
  change ((∑ i, (A^(p^s)) i i : ℤ) : R) = ∑ i, (red R (A^(p^s))) i i
  rw [Int.cast_sum]
  rfl

end AWC
