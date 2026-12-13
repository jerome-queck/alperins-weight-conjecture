module

public import AWC.OrdinaryTorsion
public import AWC.RootLifting
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction

/-! # Lifting elliptic curves and prescribing the residue of an ordinate -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

theorem lift_model (W : WeierstrassCurve S) [W.IsElliptic] :
    ∃ U : WeierstrassCurve v.valuationSubring, U.IsElliptic ∧ U.map r.hom = W := by
  obtain ⟨a,ha⟩ := r.hom_surjective W.a₁
  obtain ⟨b,hb⟩ := r.hom_surjective W.a₂
  obtain ⟨c,hc⟩ := r.hom_surjective W.a₃
  obtain ⟨d,hd⟩ := r.hom_surjective W.a₄
  obtain ⟨e,he⟩ := r.hom_surjective W.a₆
  let U : WeierstrassCurve v.valuationSubring := ⟨a,b,c,d,e⟩
  have h : U.map r.hom = W := by simp [WeierstrassCurve.map,U,ha,hb,hc,hd,he]
  have hn : r.hom U.Δ ≠ 0 := by rw [← map_Δ,h]; exact W.isUnit_Δ.ne_zero
  have hm : v U.Δ.val = 1 := Reduction.unit (s:=r) U.Δ.property hn
  refine ⟨U,(isElliptic_iff _).mpr ?_,h⟩
  have hv : v (U.Δ.val)⁻¹ ≤ 1 := by rw [map_inv₀,hm,inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨(⟨_,hv⟩ : v.valuationSubring),
    v.valuationSubring.subtype_injective ?_⟩
  exact mul_inv_cancel₀ (v.ne_zero_iff.mp (hm.trans_ne one_ne_zero))

theorem lift_y [IsAlgClosed K] {W : WeierstrassCurve v.valuationSubring}
    (x : v.valuationSubring) {b : S} (h : (W.map r.hom).toAffine.Equation (r.hom x) b) :
    ∃ y : v.valuationSubring, W.toAffine.Equation x y ∧ r.hom y = b := by
  obtain ⟨t,rfl⟩ := r.hom_surjective b
  let f := W.toAffine.polynomial.map (evalRingHom x)
  have he : (f.map r.hom).IsRoot (r.hom t) := by
    rw [IsRoot.def,eval_map_apply,show f = _ from rfl,map_evalRingHom_eval]
    rw [Affine.Equation,Affine.map_polynomial,map_mapRingHom_evalEval] at h
    exact h
  obtain ⟨y,hy,hy'⟩ := r.lift_root (Affine.monic_polynomial.map (evalRingHom x)) he
  rw [IsRoot.def,map_evalRingHom_eval] at hy
  exact ⟨y,hy,hy'⟩

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} [W.IsElliptic]
    {x y : R}

def pt (f : R →+* K) (h : W.toAffine.Equation x y) : (W.map f).toAffine.Point :=
  Affine.Point.some _ _ (Affine.equation_iff_nonsingular.mp (h.map f))

theorem pt_ne_zero (f : R →+* K) (h : W.toAffine.Equation x y) : pt f h ≠ 0 :=
  Affine.Point.some_ne_zero _

theorem kill_pt [DecidableEq K] (f : R →+* K) (h : W.toAffine.Equation x y) (n : ℕ) :
    n • pt f h = 0 ↔ f ((W.ΨSq n).eval x) = 0 := by
  rw [← eval_map_apply,← map_ΨSq,← zsmul_fromAffine_eq_zero_iff]
  exact (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ _ _).symm

end AWC.Ell
