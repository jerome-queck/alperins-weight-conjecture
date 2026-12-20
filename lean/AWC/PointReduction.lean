-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.OrdinaryTorsion
public import AWC.RootLifting
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
public import AWC.Contract
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-! # Reduction and lifting of points on elliptic curves -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} (r : Reduction v S)

/-! ## Lifting elliptic curves and prescribing the residue of an ordinate -/

section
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

end

/-! ## Functoriality of points for compatible maps of coefficients -/

section
section
open Affine.Point
variable [DecidableEq K] [DecidableEq S]
    {A : WeierstrassCurve K} {B : WeierstrassCurve S}
    {f : K →+* S}

def transport (h : A.map f = B) : A.toAffine.Point →+ B.toAffine.Point := by
  subst B
  exact AddMonoidHom.mk' (mapAlong f f.injective) (mapAlong_add f f.injective)

theorem transport_injective (h : A.map f = B) : Function.Injective (transport h) := by
  subst B
  exact mapAlong_injective f f.injective

theorem transport_some (h : A.map f = B) {x y : K} (e : A.toAffine.Nonsingular x y)
    {z t : S} (e' : B.toAffine.Nonsingular z t) (hx : f x = z) (hy : f y = t) :
    transport h (.some x y e) = .some z t e' := by
  subst B z t
  exact mapAlong_some f f.injective e

theorem transport_comp {L : Type*} [Field L] [DecidableEq L] {C : WeierstrassCurve L}
    {g : S →+* L} {u : K →+* L} (h : A.map f = B) (h' : B.map g = C) (h'' : A.map u = C)
    (he : g.comp f = u) (P : A.toAffine.Point) : transport h' (transport h P) = transport h'' P := by
  rcases P with _ | ⟨x,y,e⟩
  · simp [← zero_def]
  have a : B.toAffine.Nonsingular (f x) (f y) := h ▸ (Affine.map_nonsingular _ f.injective x y).mpr e
  have b : C.toAffine.Nonsingular (u x) (u y) := h'' ▸ (Affine.map_nonsingular _ u.injective x y).mpr e
  rw [transport_some h e a rfl rfl, transport_some h'' e b rfl rfl]
  exact transport_some h' a b (DFunLike.congr_fun he x) (DFunLike.congr_fun he y)

end

/-! ## The group homomorphism on points for a specified residue map -/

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

end

/-! ## An unramified fibre of the x-coordinate and unique lifting of the ordinate -/

def Simple {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R) : Prop :=
  2*y + W.a₁*x + W.a₃ ≠ 0

theorem simple_exists [IsAlgClosed S] (W : WeierstrassCurve S) [W.IsElliptic] :
    ∃ a b : S, W.toAffine.Equation a b ∧ Simple W a b := by
  have hn : W.Ψ₂Sq ≠ 0 := by
    rw [← ΨSq_two]
    exact ΨSq_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero two_ne_zero
  by_contra! h
  apply hn
  apply Polynomial.funext
  intro a
  obtain ⟨b,hb⟩ := W.toAffine.exists_point_on_curve a
  have he := not_ne_iff.mp (h a b hb)
  rw [← evalEval_ψ₂_sq W hb,ψ₂,Affine.evalEval_polynomialY,he,zero_pow two_ne_zero,eval_zero]

variable {W : WeierstrassCurve v.valuationSubring}

theorem lift_simple (hv : Spherical v) (x : v.valuationSubring) {b : S}
    (h : (W.map r.hom).toAffine.Equation (r.hom x) b)
    (hs : Simple (W.map r.hom) (r.hom x) b) :
    ∃ y : v.valuationSubring, W.toAffine.Equation x y ∧ r.hom y = b := by
  obtain ⟨z,rfl⟩ := r.hom_surjective b
  let d := 2*z+W.a₁*x+W.a₃
  let c := W.toAffine.polynomial.evalEval x z
  have hd : r.hom d ≠ 0 := by simpa only [Simple,map_a₁,map_a₃,d,map_add,map_mul,map_ofNat] using hs
  have hc : r.hom c = 0 := by
    rw [Affine.Equation,Affine.map_polynomial,map_mapRingHom_evalEval] at h
    exact h
  obtain ⟨t,ht,he⟩ := Reduction.solve_quadratic hv (map_one v).le
    (Reduction.unit (s:=r) d.property hd) ((r.zero c.property).mp hc)
  let u : v.valuationSubring := ⟨t,ht.le⟩
  have hu : u^2 + d*u+c = 0 := by
    apply v.valuationSubring.subtype_injective
    rw [_root_.map_zero,map_add,map_add,map_mul,map_pow]
    rw [one_mul] at he
    exact he
  refine ⟨z+u,?_,by rw [map_add,show r.hom u = 0 from (r.zero ht.le).mpr ht,add_zero]⟩
  rw [Affine.equation_iff']
  unfold c d at hu
  rw [Affine.evalEval_polynomial] at hu
  linear_combination hu

end AWC.Ell
