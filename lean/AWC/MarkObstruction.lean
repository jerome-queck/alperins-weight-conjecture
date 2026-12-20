-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GaussTranslation
public import AWC.PlaceCycles

/-! # The marks on every finite constant extension -/

@[expose] public section
noncomputable section
namespace AWC.Ell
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

variable [DecidableEq F] [DecidableEq K] [DecidableEq R]
    [DecidableEq κ] [DecidableEq T] [DecidableEq S]
    {A : WeierstrassCurve F} {W : WeierstrassCurve κ} [A.IsElliptic] [W.IsElliptic]
    {P : A.toAffine.Point} {Q : W.toAffine.Point}
    {X : (A⁄K).toAffine.Point} {Z : (W⁄T).toAffine.Point}

omit [A.IsElliptic] [W.IsElliptic] [DecidableEq F] [DecidableEq κ] in
theorem Special.change (s : Special q (A⁄K) (W⁄T)) (s' : Special r (A⁄R) (W⁄S))
    (o : Prolongation q r) (X : (A⁄K).toAffine.Point) :
    s'.hom (Ell.change (IsScalarTower.toAlgHom F K R) X) =
      Ell.change (IsScalarTower.toAlgHom κ T S) (s.hom X) := by
  rw [change_transport,change_transport]
  exact s.natural s' _ _ o.over (fun x hx => (o.restrict x hx).symm) X

omit [A.IsElliptic] [W.IsElliptic] in
theorem Special.marks (s : Special a A W) (o : Prolongation a q)
    (s' : Special q (A⁄K) (W⁄T)) (h : Lifts q β.toRingEquiv δ.toRingEquiv)
    (he : s.hom P = Q) (hx : s'.hom X = Z) (i : ℕ) :
    s'.hom (mark P β X i) = mark Q δ Z i := by
  rw [mark,mark,map_add,map_nsmul,s'.act (lifts_pow h i),s.extend s' o,he,hx]

abbrev moved (R : Type) [Field R] [DecidableEq R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] {A : WeierstrassCurve F} (P : A.toAffine.Point) (β : Gal(K/F))
    (X : (A⁄K).toAffine.Point) (i : ℕ) :=
  change (IsScalarTower.toAlgHom F K R) (mark P β X i)

abbrev marks (R : Type) [Field R] [DecidableEq R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] {A : WeierstrassCurve F} [A.IsElliptic] (P : A.toAffine.Point)
    (β : Gal(K/F)) (X : (A⁄K).toAffine.Point) (n : ℕ) :=
  labels (fun i : Fin n => place (moved R P β X i.val))

omit [A.IsElliptic] in
theorem step_moved (he : Extends σ.toRingEquiv (β^j).toRingEquiv)
    (P : A.toAffine.Point) (X : (A⁄K).toAffine.Point) (i : ℕ) :
    act σ (moved R P β X i) + base R (j • P) = moved R P β X (i+j) := by
  rw [moved,moved,commute _ _ _ he,← mark_add,map_add,change_base]

theorem cycles_moved (hp : addOrderOf P = n) (hn : 0 < n) (hb : β^n = 1)
    (hi : Injective (fun i : Fin n => mark P β X i.val))
    (he : Extends σ.toRingEquiv (β^j).toRingEquiv) {m : ℕ} (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles (shift_over σ (j • P)) (marks R P β X n) m :=
  cycles_by_shift _ _ hn (moved R P β X) (fun i => congrArg (change (IsScalarTower.toAlgHom F K R)) (mark_period hp hb X i))
    ((change_inj _).comp hi) (step_moved he P X) hm

theorem finite_shift_nsmul (hδ : IsOfFinOrder β) (hn : 0 < n) (hp : addOrderOf P = n)
    (i : ℕ) : IsOfFinOrder (shift β (i • P)) := by
  have h : 0 < addOrderOf (i • P) := Nat.pos_of_dvd_of_pos
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_comm,← hp,addOrderOf_nsmul_eq_zero,smul_zero])) hn
  exact shift_finite hδ h rfl

/-! ## A marked family excludes any lift after a small change in constants -/

variable {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ] [Algebra κ L]
    [Algebra T L] [IsScalarTower κ T L] [Fact p.Prime] [CharP κ p] [CharP T p]
    [IsAlgClosed κ] [IsAlgClosed L] (H : Marking W T L Δ p n)

variable {Y : Type} [Field Y] [Algebra R Y] [Algebra (FF A R) Y]
    [IsScalarTower R (FF A R) Y] [FiniteDimensional (FF A R) Y] [IsGalois (FF A R) Y]
    {τ : Y ≃+* Y}

variable [FiniteDimensional T S] [CharP S p]
attribute [local instance 2000] Algebra.toSMul

set_option maxHeartbeats 1600000 in
theorem Marking.obstruct (H : Marking W T L Δ p n)
    (hm : Room p b (finrank (FF A R) Y) n)
    (ha : Good a A W) (s : Special a A W) (o : Prolongation a q)
    (s' : Special q (A⁄K) (W⁄T)) (op : Prolongation q r) (hw : Complete w)
    (h : Lifts q β.toRingEquiv H.δ.toRingEquiv) (hb : β^n = 1)
    (hp : addOrderOf P = n) (hq : addOrderOf Q = n)
    (he : s.hom P = Q) (hx : s'.hom X = H.Q)
    (hσ : Extends σ.toRingEquiv (β^j).toRingEquiv)
    (hρ : Extends ρ.toRingEquiv (H.δ^j).toRingEquiv)
    (hl : Lifts r σ.toRingEquiv ρ.toRingEquiv)
    (hj : ¬ p^b ∣ j*finrank T S)
    (hc : CoreFree p Gal(Y/FF A R)) (hy : IsIntegrallyClosedIn R Y)
    (hb' : Branches p Y (marks R P β X n))
    (ht : Extends τ (shift σ (j • P))) : False := by
  let _ := fieldAlgebra W S
  let _ : IsScalarTower κ S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra T (FF W S) := ((algebraMap S (FF W S)).comp (algebraMap T S)).toAlgebra
  let _ : IsScalarTower T S (FF W S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower κ T (FF W S) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply κ S (FF W S),
      IsScalarTower.algebraMap_apply T S (FF W S),← IsScalarTower.algebraMap_apply κ T S]
  have ho := o.trans op
  have hg := ha.extend ho
  obtain ⟨z⟩ := hg.special
  obtain ⟨u,r',g⟩ := hg.gauss
  obtain ⟨l,hn,hbig⟩ := hm.periods
  have hv : 0 < n := Nat.zero_lt_of_lt hm.enough
  have hi := H.injective hq
  have hi' : Injective fun i : Fin n => mark P β X i.val := by
    intro i k e
    change mark P β X i.val = mark P β X k.val at e
    apply hi
    change mark Q H.δ H.Q i.val = mark Q H.δ H.Q k.val
    rw [← s.marks o s' h he hx,← s.marks o s' h he hx,e]
  let f := IsScalarTower.toAlgHom κ T S
  let U := fun i : Fin n => moved R P β X i.val
  let V := fun i : Fin n => change f (H.point Q i)
  have hz (i : Fin n) : z.hom (U i) = V i := by
    unfold U moved
    rw [s'.change z op,s.marks o s' h he hx]
    rfl
  have ht' := g.shift ha ho s (P:=j • P) (Q:=j • Q) (by rw [map_nsmul,he]) hl
  have hd := H.bound Q (S:=S) (h:=labelLoss p b (finrank (FF A R) Y)) (d:=finrank (FF A R) Y)
    (W⁄S).toAffine.transcendental_genericX (by
      rw [x_degree]; intro i hi;exact exponent_bound finrank_pos hj hi)
  have hfinite := finite_shift_nsmul (finite_extension hρ hv H.period) hv hq j
  refine g.obstruction hw z (P:=U) (Q:=V) (κ:=κ) hc hy
    (fun i => (powerDegree_finite T S p i).trans (H.degree _)) hd hm.enough
    ((change_inj f).comp hi) (fun i => (change_ne _).mpr (H.point_moving Q i).ne)
    (fun i => change_x _ _) hz hb' ht (shift_over _ _) (shift_over _ _) ht' hfinite
    (cycles_moved hp hv hb hi' hσ ?_) ?_ hbig
  · intro i hd'
    apply cancel_powers hj
    rw [← hn,mul_right_comm]
    exact dvd_mul_of_dvd_left hd' _
  intro V i he'
  apply cancel_powers hj
  rw [← hn]
  exact H.all_periods hq hρ V i he'

end AWC.Ell
