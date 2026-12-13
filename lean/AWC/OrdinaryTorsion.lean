module

public import AWC.OrdinaryFamily
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-! # Elliptic curves with a point of prescribed p-power order in characteristic p -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open WeierstrassCurve Polynomial
variable {k : Type*} [Field k]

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
