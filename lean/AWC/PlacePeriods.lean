module

public import AWC.PointPeriods
public import AWC.ConstantValuation

/-! # The weighted periods of all places, including inseparable residue extensions -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve
open Affine.Point (xCoord_some yCoord_some nonsingular_coords some_coords eq_of_coords
  eq_or_eq_neg_of_xCoord_eq some_ne_zero zero_def yCoord_neg)
open scoped WeierstrassCurve
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L] [IsScalarTower κ T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]

open Module TauCeti
variable {S E : Type} [Field S] [Field E] [Algebra S E]
    [Algebra T S] [Algebra κ S] [Algebra κ E] [IsScalarTower κ T S] [IsScalarTower κ S E]
    [DecidableEq E] [FiniteDimensional T S]
    {ρ : Gal(E/κ)} {σ : Gal(S/κ)} (H : Marking W T L Γ p n)

omit [DecidableEq L] in
theorem Marking.place_dvd [IsAlgClosed L] [W.IsElliptic] (hp : addOrderOf P = n) (i : ℕ)
    (hE : IsFunctionField S E) (hσ : Extends σ.toRingEquiv (H.δ^i).toRingEquiv)
    (hρ : Extends ρ.toRingEquiv σ.toRingEquiv) (Y : (W⁄E).toAffine.Point)
    (hy : act ρ Y = Y - i • base E P)
    (V : Place S E) (h : FixesPlace ρ.toRingEquiv V) :
    n ∣ i * (finrank T S * V.degree) := by
  classical
  let R := V.ResidueField
  let _ : Algebra T R := ((algebraMap S R).comp (algebraMap T S)).toAlgebra
  let _ : Algebra κ R := ((algebraMap S R).comp (algebraMap κ S)).toAlgebra
  let _ : IsScalarTower T S R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower κ S R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower κ T R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply κ S R,IsScalarTower.algebraMap_apply T S R,
      ← IsScalarTower.algebraMap_apply κ T S]
  let _ : FiniteDimensional S R := V.finiteDimensional_residueField hE
  let _ : FiniteDimensional T R := FiniteDimensional.trans T S R
  obtain ⟨d,hd,hl⟩ := place_motion V hρ h
  have hb (c : κ) : V.valuation (algebraMap κ E c) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply κ S E]
    exact V.mem_integers_iff.mp (V.algebraMap_mem_integers _)
  have he (c : κ) : (atPlace V).red (algebraMap κ E c) = algebraMap κ R c := by
    rw [IsScalarTower.algebraMap_apply κ S E,atPlace_const]
    rfl
  obtain ⟨s⟩ := (good_constant (W:=W) hb he).special
  rw [V.degree_eq_finrank,finrank_mul_finrank T S R]
  apply H.divides hp i (hd.trans hσ) (s.hom Y)
  rw [← s.act hl,hy,map_sub,map_nsmul,s.map_const hb he]

theorem act_pow_sub {Y : (W⁄E).toAffine.Point} {j : ℕ}
    (hy : act ρ Y = Y - j • base E P) (i : ℕ) :
    act (ρ^i) Y = Y - (j*i) • base E P := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',act_mul,ih,map_sub,map_nsmul,act_base,hy,sub_sub,
      Nat.mul_succ,add_nsmul,add_comm]

omit [DecidableEq L] in
theorem Marking.period_bound [IsAlgClosed L] [W.IsElliptic] (hp : addOrderOf P = n) {j : ℕ}
    (hE : IsFunctionField S E) (hσ : Extends σ.toRingEquiv (H.δ^j).toRingEquiv)
    (hρ : Extends ρ.toRingEquiv σ.toRingEquiv) (Y : (W⁄E).toAffine.Point)
    (hy : act ρ Y = Y - j • base E P)
    (V : Place S E) (i : ℕ) (h : FixesPlace (ρ.toRingEquiv^i) V) :
    n ∣ (j * finrank T S) * (i * V.degree) := by
  have he : Extends (σ^i).toRingEquiv (H.δ^(j*i)).toRingEquiv := by
    rw [pow_mul]
    exact pow_ext hσ i
  have hf : FixesPlace (ρ^i).toRingEquiv V := by
    intro y
    change V.valuation ((ρ^i) y) = _
    rw [AlgEquiv.coe_pow]
    have e := h y
    rw [RingAut.coe_pow] at e
    exact e
  convert H.place_dvd hp _ hE he (pow_ext hρ i) Y (act_pow_sub hy i) V hf using 1
  ring

end AWC.Ell
