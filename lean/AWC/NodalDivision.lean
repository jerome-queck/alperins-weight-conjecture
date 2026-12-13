module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Tactic.Tauto

/-! # Odd division polynomials at a zero of the second one -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open WeierstrassCurve Polynomial
variable {k : Type*} [Field k]


theorem pre_odd {W : WeierstrassCurve k} {x : k} (h : W.Ψ₂Sq.eval x = 0)
    (n : ℕ) (ho : Odd n) :
    (W.preΨ' n).eval x = 0 ↔ n ≠ 1 ∧ W.Ψ₃.eval x = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases ho with ⟨m,rfl⟩
    rcases m with _ | _ | m
    · simp
    · change (W.preΨ' 3).eval x = 0 ↔ 3 ≠ (1:ℕ) ∧ _
      simp
    rw [show 2 * m.succ.succ + 1 = 2*(m+2)+1 from rfl,preΨ'_odd]
    have hn : 2*(m+2)+1 ≠ 1 := by omega
    rcases Nat.even_or_odd m with hm | hm
    · have h₁ := ih (m+1) (by omega) (hm.add_one)
      have h₂ := ih (m+3) (by omega) (hm.add_odd (by decide : Odd 3))
      have ht : m+3 ≠ 1 := by omega
      simp only [ite_eq_left hm,eval_sub,eval_mul,eval_pow,h,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_sub,neg_eq_zero,mul_one,mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0),
        h₁,h₂]
      tauto
    · have h₁ := ih (m+4) (by omega) (hm.add_even (by decide : Even 4))
      have h₂ := ih (m+2) (by omega) (hm.add_even (by decide : Even 2))
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm),ite_eq_right (Nat.not_even_iff_odd.mpr hm)]
      simp [h,h₁,h₂]

theorem odd_division {W : WeierstrassCurve k} {x : k} (h : W.Ψ₂Sq.eval x = 0)
    {n : ℕ} (ho : Odd n) (hn : n ≠ 1) :
    (W.ΨSq n).eval x = 0 ↔ W.Ψ₃.eval x = 0 := by
  rw [ΨSq_ofNat,ite_eq_right (Nat.not_even_iff_odd.mpr ho),mul_one,eval_pow,pow_eq_zero_iff two_ne_zero,pre_odd h n ho]
  simp [hn]

end AWC.Ordinary
