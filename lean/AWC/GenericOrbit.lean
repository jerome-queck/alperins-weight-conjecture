-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SeedPoint
public import AWC.IndexDivisor
public import AWC.ConstantValuation
public import AWC.CurveMotion

/-! # Translation forces a degree multiple over any finite field of definition -/

@[expose] public section
noncomputable section
namespace AWC.Ell

section
open WeierstrassCurve AWC.Valued AWC.Curve
open scoped WeierstrassCurve
variable {κ T L : Type} [Field κ] [Field T] [Field L] [Algebra κ T] [Algebra κ L]
    [DecidableEq κ] [DecidableEq T] [DecidableEq L] {W : WeierstrassCurve κ}
    {n : ℕ} {δ : Gal(T/κ)} {τ : Gal(L/κ)}
    {P : W.toAffine.Point} {Q : (W⁄T).toAffine.Point}

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [Algebra T L] [IsScalarTower κ T L]
    {p : ℕ} [Fact p.Prime] [CharP T p]

section
open Module
variable {R : Type} [Field R] [Algebra T R] [Algebra κ R] [IsScalarTower κ T R]
    [DecidableEq R] {d : Gal(R/κ)}

omit [DecidableEq κ] [DecidableEq T] in
theorem embed_transport (hd : Extends d.toRingEquiv δ.toRingEquiv)
    (ht : Extends τ.toRingEquiv δ.toRingEquiv)
    (e : R →ₐ[T] L) (Y : (W⁄R).toAffine.Point) :
    change ((embedMove hd ht e).restrictScalars κ) (act d Y) =
      act τ (change (e.restrictScalars κ) Y) := by
  have he : ((embedMove hd ht e).restrictScalars κ).comp d.toAlgHom =
      τ.toAlgHom.comp (e.restrictScalars κ) := by
    ext x
    change τ (e (d.symm (d x))) = τ (e x)
    rw [d.symm_apply_apply]
  unfold act change
  rw [Affine.Point.map_map,Affine.Point.map_map,he]

variable (H : Marking W T L Γ p n)

omit [DecidableEq L] in
theorem Marking.divides [IsAlgClosed L] [W.IsElliptic]
    [FiniteDimensional T R] (hp : addOrderOf P = n) (i : ℕ)
    (hd : Extends d.toRingEquiv (H.δ^i).toRingEquiv) (Y : (W⁄R).toAffine.Point)
    (h : act d Y = Y - i • base R P) : n ∣ i * finrank T R := by
  classical
  obtain ⟨s⟩ := (constant_good H.r W).special
  let g (e : R →ₐ[T] L) := s.hom (change (e.restrictScalars κ) Y)
  have ht : Extends (H.τ^i).toRingEquiv (H.δ^i).toRingEquiv := pow_ext H.over i
  have hg (e : R →ₐ[T] L) : g (embedMove hd ht e) = g e + i • P := by
    have he := congrArg s.hom (embed_transport hd ht e Y)
    rw [h,map_sub,map_nsmul,change_base,map_sub,map_nsmul,s.constant,
      invariant_pow s H.motion] at he
    exact sub_eq_iff_eq_add.mp he
  have hu := translation_degree hd ht g _ hg
  rw [← hp,mul_comm,addOrderOf_dvd_iff_nsmul_eq_zero,mul_smul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hu

end

/-! ## The weighted periods of all places, including inseparable residue extensions -/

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

end

/-! ## The equation of semilinear translation at the generic point -/

open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

open Affine.Point (xCoord_some yCoord_some some_ne_zero eq_of_coords zero_def)
variable {E : Type} [Field E] [Algebra T E] [Algebra κ E] [IsScalarTower κ T E]
    [DecidableEq E]

omit [DecidableEq κ] [DecidableEq T] [DecidableEq E] [W.IsElliptic] in
theorem tower_eq (W : WeierstrassCurve κ) :
    ((W⁄T)⁄E).map (RingHom.id E) = W⁄E := by
  rw [WeierstrassCurve.map_id]
  exact W.map_baseChange (IsScalarTower.toAlgHom κ T E)

abbrev flatten (W : WeierstrassCurve κ) (T E : Type) [Field T] [Field E]
    [DecidableEq E] [Algebra κ T] [Algebra T E] [Algebra κ E] [IsScalarTower κ T E] :
    ((W⁄T)⁄E).toAffine.Point →+ (W⁄E).toAffine.Point :=
  transport (f:=RingHom.id E) (tower_eq W)

omit [W.IsElliptic] in
theorem flatten_base (P : W.toAffine.Point) :
    flatten W T E (Affine.Point.baseChange T E
      (Affine.Point.equivBaseChangeSelf (W⁄T).toAffine (base T P))) = base E P := by
  have he : Affine.Point.baseChange T E
      (Affine.Point.equivBaseChangeSelf (W⁄T).toAffine (base T P)) = base E (base T P) := by
    generalize base T P = Q
    rcases Q with _ | ⟨x,y,h⟩
    · rw [← zero_def,map_zero,map_zero,map_zero]
    rw [Affine.Point.equivBaseChangeSelf_some,Affine.Point.baseChange,Affine.Point.map_some]
    exact (transport_some _ h _ rfl rfl).symm
  rw [he]
  have hx : flatten W T E (base E (base T P)) =
      transport (f:=algebraMap T E) (W.map_baseChange (IsScalarTower.toAlgHom κ T E)) (base T P) :=
    transport_comp _ _ _ rfl _
  rw [hx]
  exact transport_comp _ _ _ (IsScalarTower.algebraMap_eq κ T E).symm P

attribute [local instance 2000] Algebra.toSMul

variable [Algebra κ (FF W T)] [IsScalarTower κ T (FF W T)]

def generic (W : WeierstrassCurve κ) [W.IsElliptic] (T : Type) [Field T] [Algebra κ T]
    [DecidableEq T] [Algebra κ (FF W T)] [IsScalarTower κ T (FF W T)] :
    (W⁄(FF W T)).toAffine.Point :=
  flatten W T (FF W T) (W⁄T).toAffine.genericPoint

omit [DecidableEq κ] in
theorem generic_ne : generic W T ≠ 0 := by
  rw [generic,flatten,transport_ne,Affine.genericPoint_eq_some]
  exact some_ne_zero _

omit [DecidableEq κ] in
theorem generic_x : (generic W T).xCoord = (W⁄T).toAffine.genericX := by
  rw [generic,flatten,transport_x,RingHom.id_apply,Affine.xCoord_genericPoint]

omit [DecidableEq κ] in
theorem generic_y : (generic W T).yCoord = (W⁄T).toAffine.genericY := by
  rw [generic,flatten,transport_y,RingHom.id_apply,Affine.yCoord_genericPoint]

def liftShift (δ : Gal(T/κ)) (P : W.toAffine.Point) : Gal(FF W T/κ) :=
  AlgEquiv.ofCommutes (shift δ P) (fun c => by
      change shift δ P (algebraMap κ _ c) = _
      rw [IsScalarTower.algebraMap_apply κ T (FF W T),shift_over]
      exact congrArg _ (δ.commutes _))

theorem generic_shift (δ : Gal(T/κ)) (P : W.toAffine.Point) :
    act (liftShift δ P) (generic W T) = generic W T - base (FF W T) P := by
  have h : act (liftShift δ P) (generic W T) =
      flatten W T (FF W T) (Affine.Point.map (tr T P).toAlgHom (W⁄T).toAffine.genericPoint) := by
    have hn : (W⁄T).toAffine.genericPoint ≠ 0 := by rw [Affine.genericPoint_eq_some]; exact some_ne_zero _
    apply eq_of_coords ((change_ne _).mpr generic_ne)
      ((transport_ne _).mpr ((map_ne_zero_iff _ (Affine.Point.map_injective _)).mpr hn))
    · rw [change_x,generic_x,transport_x,RingHom.id_apply,Affine.Point.xCoord_map,Affine.xCoord_genericPoint]
      change shift δ P _ = _
      rw [shift,RingAut.mul_apply,W.functionFieldGaloisAction_genericX]
      rfl
    · rw [change_y,generic_y,transport_y,RingHom.id_apply,Affine.Point.yCoord_map,Affine.yCoord_genericPoint]
      change shift δ P _ = _
      rw [shift,RingAut.mul_apply,W.functionFieldGaloisAction_genericY]
      rfl
  rw [h,tr,Affine.map_translation_genericPoint,
    Affine.translatedGenericPoint_def,map_add,map_neg,map_neg,map_neg,flatten_base]
  rfl

end AWC.Ell
