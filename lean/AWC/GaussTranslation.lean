-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GenericOrbit
public import AWC.MarkDegree
public import AWC.GaussMotion
public import AWC.LiftCyclic
public import AWC.BranchIndex

/-! # The unconditional place-period estimate for the special elliptic curve -/

@[expose] public section
noncomputable section
namespace AWC.Ell

section
open WeierstrassCurve AWC.Valued AWC.Curve
open scoped WeierstrassCurve

section
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L] [IsScalarTower κ T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]

open Module TauCeti
variable {S : Type} [Field S] [Algebra T S] [Algebra κ S] [IsScalarTower κ T S]
    [DecidableEq S] [FiniteDimensional T S] {σ : Gal(S/κ)}
    [W.IsElliptic] (H : Marking W T L Γ p n)

attribute [local instance 2000] Algebra.toSMul

abbrev fieldAlgebra (W : WeierstrassCurve κ) (S : Type) [Field S] [Algebra κ S] :
    Algebra κ (FF W S) := ((algebraMap S (FF W S)).comp (algebraMap κ S)).toAlgebra

omit [DecidableEq L] in
theorem Marking.all_periods [IsAlgClosed L] (hp : addOrderOf P = n) {j : ℕ}
    (hσ : Extends σ.toRingEquiv (H.δ^j).toRingEquiv)
    (V : Place S (FF W S)) (i : ℕ) (h : FixesPlace (shift σ (j • P)^i) V) :
    n ∣ (j * finrank T S) * (i * V.degree) := by
  let _ := fieldAlgebra W S
  let _ : IsScalarTower κ S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy := generic_shift σ (j • P)
  rw [map_nsmul] at hy
  exact H.period_bound hp (W⁄S).toAffine.isFunctionField hσ
    (ρ:=liftShift σ (j • P)) (shift_over _ _) _ hy V i h

end

/-! ## Translation at a point of good reduction preserves the Gauss valuation -/

variable {F κ K S Γ : Type} [Field F] [Field κ] [Field K] [Field S]
    [LinearOrderedCommGroupWithZero Γ] [Algebra F K] [Algebra κ S]
    [DecidableEq F] [DecidableEq κ] [DecidableEq K] [DecidableEq S]
    {A : WeierstrassCurve F} {W : WeierstrassCurve κ} [A.IsElliptic] [W.IsElliptic]
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v S}
    {u : Valuation (FF A K) Γ} {r : Reduction u (FF W S)}
    {β : Gal(K/F)} {δ : Gal(S/κ)} {P : A.toAffine.Point} {Q : W.toAffine.Point}

attribute [local instance 2000] Algebra.toSMul

theorem Gauss.shift (h : Gauss q (A⁄K) (W⁄S) r) (ha : Good a A W)
    (b : Prolongation a q) (s : Special a A W) (he : s.hom P = Q)
    (hl : Lifts q β.toRingEquiv δ.toRingEquiv) :
    Lifts r (Ell.shift β P) (Ell.shift δ Q) := by
  let _ := fieldAlgebra A K
  let _ := fieldAlgebra W S
  let _ : IsScalarTower F K (FF A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower κ S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e := b.trans h.over
  obtain ⟨s'⟩ := (ha.extend e).special
  have hn := s'.nonzero.mpr ⟨generic_ne (W:=A) (T:=K),by rw [generic_x];exact h.x.1⟩
  have hg : s'.hom (generic A K) = generic W S := by
    apply Affine.Point.eq_of_coords hn generic_ne
    · rw [(s'.info hn).2.1,generic_x,generic_x,h.x.2]
    · rw [(s'.info hn).2.2,generic_y,generic_y,h.y.2]
  have hm : s'.hom (act (liftShift β P) (generic A K)) = act (liftShift δ Q) (generic W S) := by
    rw [generic_shift,generic_shift,map_sub,hg,s.extend s' e,he]
  have hn' : s'.hom (act (liftShift β P) (generic A K)) ≠ 0 := by
    rw [hm,act,change_ne]
    exact generic_ne
  have hx := (s'.nonzero.mp hn').2
  obtain ⟨hy,hx',hy'⟩ := s'.info hn'
  simp only [hm,act,change_x,change_y,generic_x,generic_y] at hx hy hx' hy'
  exact h.motion hl (shift_over _ _) (shift_over _ _) ⟨hx,hx'.symm⟩ ⟨hy,hy'.symm⟩

end

/-! ## The residue action on a finite extension of the constant field -/

open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K R κ T S Γ : Type} [Field F] [Field K] [Field R] [Field κ] [Field T] [Field S]
    [LinearOrderedCommGroupWithZero Γ] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [Algebra κ T] [Algebra T S] [Algebra κ S] [IsScalarTower κ T S]
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {w : Valuation R Γ} {r : Reduction w S}
    {β : Gal(K/F)} {δ : Gal(T/κ)} {σ : Gal(R/F)} {ρ : Gal(S/κ)}
    {n i j p b d : ℕ}

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem lifts_pow (h : Lifts q β.toRingEquiv δ.toRingEquiv) (j : ℕ) :
    Lifts q (β^j).toRingEquiv (δ^j).toRingEquiv := by
  induction j with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | succ j ih =>
    rw [pow_succ',pow_succ']
    constructor
    · intro x
      change v (β ((β^j) x)) = _
      exact (h.val _).trans (ih.val _)
    · intro x hx
      change δ ((δ^j) _) = q.red (β ((β^j) x))
      exact (congrArg δ (ih.red x hx)).trans (h.red _ ((ih.val _).trans_le hx))

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem finite_extension [FiniteDimensional T S] (h : Extends ρ.toRingEquiv (δ^j).toRingEquiv)
    (hn : 0 < n) (he : δ^n = 1) : IsOfFinOrder ρ := by
  have he' : (δ^j)^n = 1 := by rw [← pow_mul,mul_comm,pow_mul,he,one_pow]
  let f : Gal(T/κ) →* (T ≃+* T) := ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  have hh : IsOfFinOrder (δ^j).toRingEquiv :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,show f (δ^j)^n = 1 by rw [← map_pow,he',map_one]⟩
  obtain ⟨k,hk,hk'⟩ := isOfFinOrder_iff_pow_eq_one.mp (h.finite hh)
  have heq : (ρ^k).toRingEquiv = ρ.toRingEquiv^k :=
    map_pow (show Gal(S/κ) →* (S ≃+* S) from
        ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩) _ _
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,AlgEquiv.ext fun x =>
    DFunLike.congr_fun (heq.trans hk') x⟩

omit [IsScalarTower F K R] in
theorem motion_over [FiniteDimensional K R] (hv : Complete v)
    (o : Prolongation q r) (h : Lifts q β.toRingEquiv δ.toRingEquiv)
    (he : Extends σ.toRingEquiv (β^j).toRingEquiv) :
    ∃ ρ : Gal(S/κ), Extends ρ.toRingEquiv (δ^j).toRingEquiv ∧ Lifts r σ.toRingEquiv ρ.toRingEquiv := by
  have hl := lifts_pow h j
  have e : w.comap σ.toRingEquiv.toRingHom = w :=
    unique_extension hv.spherical hv.onto (fun x => by
      change w (σ.toRingEquiv (algebraMap K R x)) = _
      rw [he,o.over,hl.val]) o.over
  obtain ⟨f,hf⟩ := reduce_motion r σ.toRingEquiv (fun x => DFunLike.congr_fun e x)
  have hδ := o.extends_motion he hf hl
  have hc (c : κ) : f (algebraMap κ S c) = algebraMap κ S c := by
    rw [IsScalarTower.algebraMap_apply κ T S,hδ]
    exact congrArg _ ((δ^j).commutes _)
  exact ⟨AlgEquiv.ofCommutes f hc,hδ,hf⟩

omit [IsScalarTower F K R] [IsScalarTower κ T S] in
theorem extend_constants (q : Reduction v T) (hv : Complete v)
    (R : Type) [Field R] [Algebra K R] [FiniteDimensional K R] :
    ∃ (S : Type) (_ : Field S) (_ : Algebra T S) (w : Valuation R Γ) (r : Reduction w S),
      Prolongation q r ∧ Complete w ∧ FiniteDimensional T S ∧ finrank T S = finrank K R := by
  obtain ⟨w,hw⟩ := Valued.extend v hv.root R
  let r := Reduction.canonical w
  obtain ⟨g,hg⟩ := reduce_map q r (algebraMap K R) hw
  let _ := g.toAlgebra
  have he : Prolongation q r := ⟨hw,fun x hx => (hg _ hx).symm⟩
  exact ⟨_,inferInstance,inferInstance,w,r,he,hv.finite hw,he.finite hv.onto,
    he.degree hv.spherical hv.onto⟩

end AWC.Ell
