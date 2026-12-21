-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Tactic.Tauto
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Roots
public import Mathlib.Tactic.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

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

/-! ## A family with a nonconstant p-division polynomial in odd characteristic -/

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

/-! ## Elliptic curves with a point of prescribed p-power order in characteristic p -/

open TauCeti.Isogeny

theorem char_two [CharP k 2] : ∃ W : WeierstrassCurve k, W.IsElliptic ∧
    (W.ΨSq (2:ℕ)).eval 0 = 0 := by
  let W : WeierstrassCurve k := ⟨1,0,0,0,1⟩
  have h : (2:k) = 0 := CharP.cast_eq_zero k 2
  have hd : W.Δ = -1 := by
    simp [W,Δ,b₂,b₄,b₆,b₈]
    right
    linear_combination 2 * h
  refine ⟨W,(isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (hd.trans_ne (neg_ne_zero.mpr one_ne_zero))),?_⟩
  rw [show ((2:ℕ):ℤ) = 2 by decide, ΨSq_two]
  simp [W,Ψ₂Sq,b₆]
  linear_combination 2 * h

variable [IsAlgClosed k] [DecidableEq k]

omit [DecidableEq k] in
theorem ordinary (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧ ∃ x : k, (W.ΨSq p).eval x = 0 := by
  rcases hp.out.eq_two_or_odd with h|h
  · subst p
    obtain ⟨W,hW,h⟩ := char_two (k:=k)
    exact ⟨W,hW,0,h⟩
  have h2 : (2:k) ≠ 0 := by
    have he : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hp.out.two_le; omega
    simpa using mt (CharP.cast_eq_zero_iff k p 2).mp he
  obtain ⟨W,hW,he⟩ := exists_good h2 (Nat.odd_iff.mpr h) hp.out.ne_one
  refine ⟨W,hW, IsAlgClosed.exists_root _ ?_⟩
  intro hd
  apply he
  rw [eq_C_of_natDegree_eq_zero (by rw [natDegree,hd]; rfl : (W.ΨSq p).natDegree = 0),eval_C,eval_C]

theorem nsmul_surjective (W : WeierstrassCurve k) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun P : W.toAffine.Point => n • P) := by
  have h : n • (1 : Hom W.toAffine W.toAffine) ≠ 0 := by rw [nsmul_one]; exact Nat.cast_ne_zero.mpr hn
  intro P
  obtain ⟨Q,hQ⟩ := Hom.pointMap_surjective h P
  rw [Hom.nsmul_pointMap,Hom.one_def,Hom.id_pointMap] at hQ
  exact ⟨Q,hQ⟩

theorem torsion (p s : ℕ) [hp : Fact p.Prime] [CharP k p] :
    ∃ (W : WeierstrassCurve k) (_ : W.IsElliptic) (P : W.toAffine.Point),
      addOrderOf P = p ^ (s+1) := by
  obtain ⟨W,hW,x,hx⟩ := ordinary (k:=k) p
  obtain ⟨y,hns,h⟩ := W.eval_ΨSq_eq_zero_iff_exists_zsmul_eq_zero.mp hx
  obtain ⟨P,hP⟩ := nsmul_surjective W (pow_ne_zero s hp.out.ne_zero) (.some x y hns)
  change p ^ s • P = _ at hP
  refine ⟨W,hW,P,addOrderOf_eq_prime_pow (hP.trans_ne (Affine.Point.some_ne_zero hns)) ?_⟩
  rw [pow_succ',mul_smul,hP]
  exact zsmul_fromAffine_eq_zero_iff.mp h

end AWC.Ordinary
