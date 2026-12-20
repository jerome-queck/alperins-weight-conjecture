-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.MarkObstruction
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality

/-! # A family of markings with long periods -/

@[expose] public section
noncomputable section
namespace AWC.Ell

/-! ## A characteristic-zero obstruction over every finite extension of constants -/

section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
    {A : WeierstrassCurve F} [A.IsElliptic]
    {P : A.toAffine.Point} {β : Gal(K/F)} {X : (A⁄K).toAffine.Point}
    {n j p b d : ℕ}

structure Rigid (p b d n : ℕ) (P : A.toAffine.Point) (β : Gal(K/F))
    (X : (A⁄K).toAffine.Point) : Prop where
  positive : 0 < n
  order : addOrderOf P = n
  period : β^n = 1
  distinct : Injective fun i : Fin n => mark P β X i.val
  affine : ∀ i : Fin n, mark P β X i.val ≠ 0
  exclude : ∀ (R : Type) [Field R] [DecidableEq R] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [FiniteDimensional K R] (j : ℕ) (σ : Gal(R/F)),
    Extends σ.toRingEquiv (β^j).toRingEquiv →
    ∀ (Y : Type) [Field Y] [Algebra R Y] [Algebra (FF A R) Y]
      [IsScalarTower R (FF A R) Y] [FiniteDimensional (FF A R) Y] [IsGalois (FF A R) Y],
      finrank (FF A R) Y = d → CoreFree p Gal(Y/FF A R) → IsIntegrallyClosedIn R Y →
      Branches p Y (marks R P β X n) →
      ∀ (τ : Y ≃+* Y), Extends τ (shift σ (j • P)) → p^b ∣ j*finrank K R

theorem Room.mono {e : ℕ} (h : Room p b d n) (he : e ≤ d) : Room p b e n := by
  have : labelLoss p b e ≤ labelLoss p b d :=
    Nat.add_le_add_left (Nat.log_mono_right (Nat.mul_le_mul_left 2 he)) (b-1)
  obtain ⟨ha,z,hz,hb⟩ := h
  refine ⟨by omega,z,hz,lt_of_le_of_lt ?_ hb⟩
  exact Nat.mul_le_mul (by omega) he

variable {κ T Γ : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] [LinearOrderedCommGroupWithZero Γ]
    {W : WeierstrassCurve κ} [W.IsElliptic] {Q : W.toAffine.Point}
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ] [Algebra κ L]
    [Algebra T L] [IsScalarTower κ T L] [Fact p.Prime] [CharP κ p] [CharP T p]
    [IsAlgClosed κ] [IsAlgClosed L]

set_option maxHeartbeats 1000000 in
theorem Marking.rigid_up_to (H : Marking W T L Δ p n) (hm : Room p b d n)
    (ha : Good a A W) (s : Special a A W) (o : Prolongation a q) (hv : Complete v)
    (h : Lifts q β.toRingEquiv H.δ.toRingEquiv) (hb : β^n = 1)
    (hp : addOrderOf P = n) (hq : addOrderOf Q = n)
    (he : s.hom P = Q) :
    ∃ X, ∀ e ≤ d, Rigid p b e n P β X := by
  have hg := ha.extend o
  obtain ⟨s'⟩ := hg.special
  obtain ⟨X,hx⟩ := hg.lift hv.spherical H.Q H.moving.ne H.moving.simple s'
  have hi := H.injective hq
  have hh (i : Fin n) : s'.hom (mark P β X i.val) = H.point Q i :=
    s.marks o s' h he hx _
  refine ⟨X,fun e he' => ⟨Nat.zero_lt_of_lt hm.enough,hp,hb,?_,?_,?_⟩⟩
  · intro i k e
    exact hi ((hh i).symm.trans ((congrArg s'.hom e).trans (hh k)))
  · intro i e
    exact (H.point_moving Q i).ne (by rw [← hh,e,map_zero])
  intro R _ _ _ _ _ _ j σ hσ Y _ _ _ _ _ _ hd hc hy hr τ ht
  obtain ⟨S,_,_,w,r,op,hw,hf,heq⟩ := extend_constants q hv R
  let _ := hf
  let _ : Algebra κ S := ((algebraMap T S).comp (algebraMap κ T)).toAlgebra
  let _ : IsScalarTower κ T S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := charP_of_injective_algebraMap (algebraMap T S).injective p
  let _ : DecidableEq S := Classical.decEq S
  obtain ⟨ρ,hρ,hl⟩ := motion_over hv op h hσ
  rw [← heq]
  by_contra hj
  exact H.obstruct (hd.symm ▸ hm.mono he') ha s o s' op hw h hb hp hq he hx hσ hρ hl hj hc hy hr ht

theorem Marking.rigid (H : Marking W T L Δ p n) (hm : Room p b d n)
    (ha : Good a A W) (s : Special a A W) (o : Prolongation a q) (hv : Complete v)
    (h : Lifts q β.toRingEquiv H.δ.toRingEquiv) (hb : β^n = 1)
    (hp : addOrderOf P = n) (hq : addOrderOf Q = n)
    (he : s.hom P = Q) :
    ∃ X, Rigid p b d n P β X := by
  obtain ⟨X,hX⟩ := H.rigid_up_to hm ha s o hv h hb hp hq he
  exact ⟨X,hX d le_rfl⟩

end

/-! ## Simultaneous good reduction of a curve and a point of exact p-power order -/

section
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

end

/-! ## Unconditional existence of the rigid marked curves -/

open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
    {A : WeierstrassCurve F} [A.IsElliptic]
    {P : A.toAffine.Point} {β : Gal(K/F)} {X : (A⁄K).toAffine.Point}
    {n j p b d : ℕ}

open Cardinal
variable {κ Γ : Type} [Field κ] [DecidableEq κ] [LinearOrderedCommGroupWithZero Γ]
    {t : Valuation F Γ} (a : Reduction t κ) [IsAlgClosed F] [Fact p.Prime] [CharP κ p]

theorem good_torsion (a : Reduction t κ) (p s : ℕ) [Fact p.Prime] [CharP κ p] :
    ∃ (A : WeierstrassCurve F) (W : WeierstrassCurve κ) (_ : A.IsElliptic) (_ : W.IsElliptic)
      (S : Special a A W) (P : A.toAffine.Point),
      Good a A W ∧ addOrderOf P = p^(s+1) ∧ addOrderOf (S.hom P) = p^(s+1) := by
  obtain ⟨U,hU,x,y,e,hx,hy⟩ := lift_torsion a p s
  have h : Good a (U.map t.valuationSubring.subtype) (U.map a.hom) :=
    ⟨U,hU,rfl,rfl⟩
  obtain ⟨S⟩ := h.special
  let P := pt t.valuationSubring.subtype e
  have hn := S.nonzero.mpr ⟨pt_ne_zero _ e,by rw [pt_x];exact x.property⟩
  have he : S.hom P = pt a.hom e := by
    apply Affine.Point.eq_of_coords hn (pt_ne_zero _ _)
    · rw [(S.info hn).2.1,pt_x,pt_x];rfl
    · rw [(S.info hn).2.2,pt_y,pt_y];rfl
  exact ⟨_,_,inferInstance,inferInstance,S,P,h,hx,he.symm ▸ hy⟩

theorem over_seed [Countable κ] [Countable Γ] [Countable F] [CharZero F] [IsAlgClosed κ]
    (a : Reduction t κ) (ho : Surjective t) (hp : t p < 1)
    {l : ℕ} (hm : Room p b d (p^(l+1))) :
    ∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra F K)
      (A : WeierstrassCurve F) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/F)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ ∀ e ≤ d, Rigid p b e (p^(l+1)) P β X := by
  obtain ⟨A,W,_,_,S,P,h,hP,hQ⟩ := good_torsion a p l
  obtain ⟨T,L,Δ,_,_,_,_,_,_,_,_,_,_,_,⟨H⟩⟩ := marking p (l+1) W
  obtain ⟨K,_,_,v,q,β,o,hv,hb,hl⟩ :=
    lift_cyclic a ho hp H.δ (Nat.zero_lt_of_lt hm.enough) H.period
  let _ := Classical.decEq K
  obtain ⟨X,hX⟩ := H.rigid_up_to hm h S o hv hl hb hP hQ rfl
  exact ⟨K,inferInstance,inferInstance,inferInstance,A,inferInstance,P,β,X,hv.char,hv.card,hX⟩

abbrev Numbers := AlgebraicClosure ℚ

/-- One curve and one set of marks work for every degree up to d. -/
theorem rigid_family_at (p b d s : ℕ) [Fact p.Prime] [DecidableEq Numbers]
    (hs : threshold p b d ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra Numbers K)
      (A : WeierstrassCurve Numbers) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/Numbers)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ ∀ m ≤ d, Rigid p b m (p^s) P β X := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ _) hs))
  have hm := room hs
  obtain ⟨Γ,_,_,v,ho,_,hp,_,_,_⟩ := padic_seed p
  let _ := countable_algebraic ℚ Numbers
  let _ := Classical.decEq (Reduction.Residue v)
  exact over_seed (Reduction.canonical v) ho hp hm

theorem rigid_family (p b d s : ℕ) [Fact p.Prime] [DecidableEq Numbers] :
    ∃ (e : ℕ) (_ : s ≤ e) (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra Numbers K)
      (A : WeierstrassCurve Numbers) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/Numbers)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ Rigid p b d (p^e) P β X := by
  obtain ⟨K,_,_,_,A,_,P,β,X,hk,hc,h⟩ := rigid_family_at p b d (max s _) (le_max_right _ _)
  exact ⟨_,le_max_left _ _,K,_,_,_,A,_,P,β,X,hk,hc,h d le_rfl⟩

end AWC.Ell
