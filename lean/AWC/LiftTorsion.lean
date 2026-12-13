module

public import AWC.IntegralCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-! # Simultaneous good reduction of a curve and a point of exact p-power order -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

variable [DecidableEq K] [DecidableEq S] [IsAlgClosed K]

theorem lift_torsion (p s : ℕ) [hp : Fact p.Prime] [CharP S p] :
    ∃ (W : WeierstrassCurve v.valuationSubring) (_ : W.IsElliptic)
      (x y : v.valuationSubring) (h : W.toAffine.Equation x y),
      addOrderOf (pt v.valuationSubring.subtype h) = p^(s+1) ∧
      addOrderOf (pt r.hom h) = p^(s+1) := by
  have := r.algClosed
  obtain ⟨U,hU,P,hP⟩ := Ordinary.torsion (k:=S) p s
  obtain ⟨W,hW,rfl⟩ := lift_model r U
  have hl : p^s • P ≠ 0 := by
    rw [ne_eq,← addOrderOf_dvd_iff_nsmul_eq_zero,hP]
    exact fun e => (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self s)).not_ge
      (Nat.le_of_dvd (pow_pos hp.out.pos _) e)
  have hh : p^(s+1) • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  rcases P with _ | ⟨a,b,hab⟩
  · exact (hl (smul_zero _)).elim
  have hn : (W.ΨSq ((p^(s+1):ℕ):ℤ)).map r.hom ≠ 0 := by
    rw [← map_ΨSq]
    exact ΨSq_ne_zero_of_Δ_ne_zero _ (W.map r.hom).isUnit_Δ.ne_zero
      (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.out.ne_zero))
  have ha : ((W.ΨSq ((p^(s+1):ℕ):ℤ)).map r.hom).IsRoot a := by
    rw [← map_ΨSq,IsRoot.def,eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ hab,
      zsmul_fromAffine_eq_zero_iff]
    exact hh
  obtain ⟨x,hx,rfl⟩ := r.lift_any_root hn ha
  obtain ⟨y,hy,rfl⟩ := lift_y r x hab.left
  refine ⟨W,hW,x,y,hy,addOrderOf_eq_prime_pow ?_ ?_,hP⟩
  · intro he
    apply hl
    change p^s • pt r.hom hy = 0
    rw [kill_pt, (map_eq_zero_iff _ v.valuationSubring.subtype_injective).mp
      ((kill_pt _ _ _).mp he),map_zero]
  · rw [kill_pt,show (W.ΨSq ((p^(s+1):ℕ):ℤ)).eval x = 0 from hx,map_zero]

end AWC.Ell
