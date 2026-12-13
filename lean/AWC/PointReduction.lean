module

public import AWC.PointMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality

/-! # The group homomorphism on points for a specified residue map -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

open IsLocalRing Affine.Point
variable [DecidableEq K] [DecidableEq S]
    (W : WeierstrassCurve v.valuationSubring) [W.IsElliptic]

theorem red_hom_exists :
    ∃ l : (W.map v.valuationSubring.subtype).toAffine.Point →+ (W.map r.hom).toAffine.Point,
      (∀ {x y : v.valuationSubring} (h : W.toAffine.Equation x y),
        l (pt v.valuationSubring.subtype h) = pt r.hom h) ∧
      ∀ {x y : K} (h : (W.map v.valuationSubring.subtype).toAffine.Nonsingular x y),
        1 < v x → l (.some x y h) = 0 := by
  classical
  let A := W.map v.valuationSubring.subtype
  let _ : WeierstrassCurve.IsIntegral v.valuationSubring A := ⟨W,rfl⟩
  let U := integralModel v.valuationSubring A
  have he : U = W := WeierstrassCurve.map_injective v.valuationSubring.subtype_injective
    (baseChange_integralModel_eq v.valuationSubring A)
  let _ : U.IsElliptic := he.symm ▸ ‹W.IsElliptic›
  let t := Reduction.canonical v
  obtain ⟨g,hg⟩ := reduce_map t r (RingHom.id K) (fun _ => rfl)
  have hh (x : v.valuationSubring) : g (residue v.valuationSubring x) = r.hom x := by
    have h : t.red x.val = residue v.valuationSubring x := by
      change (if h : v x.val ≤ 1 then residue v.valuationSubring ⟨x.val,h⟩ else 0) = _
      exact dite_eq_left (show v x.val ≤ 1 from x.property)
    rw [← h]; exact hg _ x.property
  have hd : (U.map (residue v.valuationSubring)).map g = W.map r.hom := by
    rw [WeierstrassCurve.map_map,he,show g.comp (residue v.valuationSubring) = r.hom from RingHom.ext hh]
  refine ⟨(transport hd).comp (reductionHom v),?_,?_⟩
  · intro x y h
    have heq : U.toAffine.Equation x y := he.symm ▸ h
    have hn := Affine.equation_iff_nonsingular.mp (heq.map (residue v.valuationSubring))
    erw [AddMonoidHom.comp_apply,pt,reductionHom_some_of_valuation_le_one v _ x.property hn]
    exact transport_some hd hn _ (hh x) (hh y)
  · intro x y h hx
    rw [AddMonoidHom.comp_apply,reductionHom_some_of_one_lt v h hx,_root_.map_zero]

def red := (red_hom_exists r W).choose

variable {r W}

theorem red_pt (r : Reduction v S) {x y : v.valuationSubring} (h : W.toAffine.Equation x y) :
    red r W (pt v.valuationSubring.subtype h) = pt r.hom h :=
  (red_hom_exists r W).choose_spec.1 h

theorem red_pole (r : Reduction v S) {x y : K}
    (h : (W.map v.valuationSubring.subtype).toAffine.Nonsingular x y) (hx : 1 < v x) :
    red r W (.some x y h) = 0 := (red_hom_exists r W).choose_spec.2 h hx

theorem integral_pt (P : (W.map v.valuationSubring.subtype).toAffine.Point)
    (hne : red r W P ≠ 0) : ∃ (x y : v.valuationSubring) (h : W.toAffine.Equation x y),
      P = pt v.valuationSubring.subtype h := by
  rcases P with _ | ⟨a,b,e⟩
  · exact (hne (_root_.map_zero _)).elim
  have ha : v a ≤ 1 := le_of_not_gt fun h => hne (red_pole r e h)
  let _ : WeierstrassCurve.IsIntegral v.valuationSubring (W.map v.valuationSubring.subtype) := ⟨W,rfl⟩
  have hb := Affine.valuation_y_le_one_of_valuation_x_le_one v e.left ha
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,(W.toAffine.map_equation v.valuationSubring.subtype_injective _ _).mp e.left,rfl⟩

end AWC.Ell
