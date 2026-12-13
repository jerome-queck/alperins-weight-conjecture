module

public import AWC.NodalDivision
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
public import Mathlib.Tactic.Ring

/-! # A family with a nonconstant p-division polynomial in odd characteristic -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open WeierstrassCurve Polynomial
variable {k : Type*} [Field k]


def family {A : Type*} [CommRing A] (a : A) : WeierstrassCurve A :=
  ⟨0,1,0,0,a⟩

theorem nodal_values {p : ℕ} (ho : Odd p) (hp : p ≠ 1) :
    ((family (0:k)).ΨSq p).eval (-1) ≠ ((family (0:k)).ΨSq p).eval 0 := by
  have h : (family (0:k)).Ψ₂Sq.eval 0 = 0 := by simp [Ψ₂Sq,b₆,family]
  have h' : (family (0:k)).Ψ₂Sq.eval (-1) = 0 := by
    simp [Ψ₂Sq,b₂,b₄,b₆,family]; ring
  have he : (family (0:k)).Ψ₃.eval (-1) = -1 := by
    simp [Ψ₃,b₂,b₄,b₆,b₈,family]; ring
  have hz : (family (0:k)).Ψ₃.eval 0 = 0 := by simp [Ψ₃,b₈,family]
  rw [(odd_division h ho hp).mpr hz,ne_eq,odd_division h' ho hp,he]
  exact neg_ne_zero.mpr one_ne_zero

theorem delta_nonzero (h : (2:k) ≠ 0) : (family (X : k[X])).Δ ≠ 0 := by
  have he : (family (X : k[X])).Δ = C (-(2:k)^6) * X - C 432 * X^2 := by
    simp [Δ,b₂,b₄,b₆,b₈,family, map_ofNat]; ring
  intro e
  have hc := congrArg (fun f : k[X] => f.coeff 1) (he.symm.trans e)
  simp only [coeff_sub,coeff_C_mul,coeff_X,coeff_X_pow,show (1:ℕ) ≠ 2 by decide,↓reduceIte,mul_one,mul_zero,sub_zero,coeff_zero] at hc
  exact neg_ne_zero.mpr (pow_ne_zero 6 h) hc

def test (k : Type*) [Field k] (p : ℕ) : k[X] :=
  ((family (X : k[X])).ΨSq p).eval (-1) - ((family (X : k[X])).ΨSq p).eval 0

theorem test_eval (p : ℕ) (a : k) :
    (test k p).eval a =
      ((family a).ΨSq p).eval (-1) - ((family a).ΨSq p).eval 0 := by
  have he : (family (X : k[X])).map (evalRingHom a) = family a := by
    simp [WeierstrassCurve.map,family]
  unfold test
  rw [eval_sub]
  change evalRingHom a _ - evalRingHom a _ = _
  rw [← eval_map_apply,← eval_map_apply,← map_ΨSq,he,map_neg,map_one,map_zero]

theorem exists_good [Infinite k] (h : (2:k) ≠ 0) {p : ℕ} (ho : Odd p) (hp : p ≠ 1) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      (W.ΨSq p).eval (-1) ≠ (W.ΨSq p).eval 0 := by
  have ht : test k p ≠ 0 := by
    intro hz
    have hh := test_eval p (0:k)
    rw [hz,eval_zero] at hh
    exact nodal_values ho hp (sub_eq_zero.mp hh.symm)
  have hn := mul_ne_zero (delta_nonzero h) ht
  by_contra! he
  apply hn
  apply Polynomial.funext
  intro x
  rw [eval_zero,eval_mul,test_eval]
  have hh : (family (X : k[X])).map (evalRingHom x) = family x := by
    simp [WeierstrassCurve.map,family]
  have hd : (family (X : k[X])).Δ.eval x = (family x).Δ := by
    rw [← hh,map_Δ];rfl
  rw [hd]
  by_cases hz : (family x).Δ = 0
  · rw [hz,zero_mul]
  rw [he _ ((isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hz)),sub_self,mul_zero]

end AWC.Ordinary
