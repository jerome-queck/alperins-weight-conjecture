-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.ChangeConstants
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
public import AWC.RigidFamily
public import AWC.ConstantInertia

/-! # Divisibility from rigid markings -/

@[expose] public section
noncomputable section
namespace AWC.Ell

/-! ## The composite of an elliptic function field and an algebraic constant extension -/

section
section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module IntermediateField
open scoped WeierstrassCurve
variable {K R : Type} [Field K] [Field R] [Algebra K R]
    {B : WeierstrassCurve K} {D : WeierstrassCurve R}

attribute [local instance 2000] Algebra.toSMul
variable {U : Type} [Field U] [Algebra K U] [Algebra R U] [IsScalarTower K R U]
    [Algebra B.toAffine.FunctionField U] [IsScalarTower K B.toAffine.FunctionField U]

theorem lift_equation (h : B.map (algebraMap K R) = D) :
    (D⁄U).toAffine.Equation (algebraMap B.toAffine.FunctionField U B.toAffine.genericX)
      (algebraMap B.toAffine.FunctionField U B.toAffine.genericY) := by
  subst D
  have he : (B.map (algebraMap K R))⁄U = B⁄U :=
    B.map_baseChange (IsScalarTower.toAlgHom K R U)
  rw [he]
  exact (B.toAffine.baseChange_equation
    (IsScalarTower.toAlgHom K B.toAffine.FunctionField U).injective _ _).mpr
      B.toAffine.equation_genericX_genericY

theorem square [Algebra.IsAlgebraic K R] (h : B.map (algebraMap K R) = D) :
    ∃ (_ : Algebra B.toAffine.FunctionField D.toAffine.FunctionField)
      (_ : Algebra D.toAffine.FunctionField U) (_ : IsScalarTower R D.toAffine.FunctionField U)
      (_ : IsScalarTower B.toAffine.FunctionField D.toAffine.FunctionField U),
      algebraMap B.toAffine.FunctionField D.toAffine.FunctionField = changeField h := by
  have hx : Transcendental R (algebraMap B.toAffine.FunctionField U B.toAffine.genericX) :=
    Transcendental.extendScalars (R:=K) R ((transcendental_algebraMap_iff
      (algebraMap B.toAffine.FunctionField U).injective).mpr B.toAffine.transcendental_genericX)
  let f := Affine.functionFieldLift (lift_equation h) hx
  have H : algebraMap B.toAffine.FunctionField U = f.toRingHom.comp (changeField h) := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · rw [RingHom.comp_apply,changeField_const,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        f.commutes,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    · rw [RingHom.comp_apply,changeField_x]
      exact (Affine.functionFieldLift_genericX _ _).symm
    · rw [RingHom.comp_apply,changeField_y]
      exact (Affine.functionFieldLift_genericY _ _).symm
  let _ := (changeField h).toAlgebra
  let _ := f.toRingHom.toAlgebra
  exact ⟨inferInstance,inferInstance,IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm,
    IsScalarTower.of_algebraMap_eq' H,rfl⟩

variable [Algebra B.toAffine.FunctionField D.toAffine.FunctionField]
    [Algebra D.toAffine.FunctionField U] [IsScalarTower R D.toAffine.FunctionField U]
    [IsScalarTower B.toAffine.FunctionField D.toAffine.FunctionField U]

omit [Algebra K R] [Algebra K U] [IsScalarTower K R U] [IsScalarTower K B.toAffine.FunctionField U] in
theorem generated_by_coords
    (hx : algebraMap B.toAffine.FunctionField D.toAffine.FunctionField B.toAffine.genericX =
      D.toAffine.genericX)
    (hy : algebraMap B.toAffine.FunctionField D.toAffine.FunctionField B.toAffine.genericY =
      D.toAffine.genericY) :
    Arithmetic.Generated B.toAffine.FunctionField R D.toAffine.FunctionField U := by
  intro f hf e
  have hg : f.toRingEquiv.toRingHom.comp (algebraMap D.toAffine.FunctionField U) =
      algebraMap D.toAffine.FunctionField U := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
      exact hf _
    · rw [RingHom.comp_apply,← hx,← IsScalarTower.algebraMap_apply]
      exact f.commutes _
    · rw [RingHom.comp_apply,← hy,← IsScalarTower.algebraMap_apply]
      exact f.commutes _
  exact DFunLike.congr_fun hg e

end

/-! ## Commutativity of a semilinear translation with a change of constants -/

section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K R : Type} [Field F] [Field K] [Field R] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] [DecidableEq R]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)} {σ : Gal(R/F)}
    {P : A.toAffine.Point} {n j p b : ℕ} {X : (A⁄K).toAffine.Point}

variable [Algebra (FF A K) (FF A R)]

def Canonical (A : WeierstrassCurve F) (K R : Type) [Field K] [Field R] [Algebra F K]
    [Algebra K R] [Algebra F R] [IsScalarTower F K R] [Algebra (FF A K) (FF A R)] : Prop :=
  algebraMap (FF A K) (FF A R) =
    changeField (K:=K) (R:=R) (A.map_baseChange (IsScalarTower.toAlgHom F K R))

omit [DecidableEq F] [DecidableEq K] [DecidableEq R] [A.IsElliptic] in
theorem Canonical.x (h : Canonical A K R) :
    algebraMap (FF A K) (FF A R) (A⁄K).toAffine.genericX = (A⁄R).toAffine.genericX := by
  rw [h]
  exact changeField_x _

omit [DecidableEq F] [DecidableEq K] [DecidableEq R] [A.IsElliptic] in
theorem Canonical.y (h : Canonical A K R) :
    algebraMap (FF A K) (FF A R) (A⁄K).toAffine.genericY = (A⁄R).toAffine.genericY := by
  rw [h]
  exact changeField_y _

variable [Algebra K (FF A R)] [IsScalarTower K R (FF A R)]
    [IsScalarTower K (FF A K) (FF A R)]

theorem Canonical.shift (h : Canonical A K R)
    (hs : Extends σ.toRingEquiv β.toRingEquiv) (P : A.toAffine.Point) :
    Extends (Ell.shift σ P) (Ell.shift β P) := by
  let _ := fieldAlgebra A K
  let _ := fieldAlgebra A R
  let _ : IsScalarTower F K (FF A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower F R (FF A R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower F (FF A K) (FF A R) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply F R (FF A R),IsScalarTower.algebraMap_apply F K R,
      IsScalarTower.algebraMap_apply F K (FF A K),h]
    exact (changeField_const _ _).symm
  let f := IsScalarTower.toAlgHom F (FF A K) (FF A R)
  have hq : change f (generic A K) = generic A R := by
    apply Affine.Point.eq_of_coords ((change_ne _).mpr generic_ne) generic_ne
    · rw [change_x,generic_x,generic_x]
      exact h.x
    · rw [change_y,generic_y,generic_y]
      exact h.y
  have he : act (liftShift σ P) (generic A R) = change f (act (liftShift β P) (generic A K)) := by
    rw [generic_shift,generic_shift,map_sub,hq,change_base]
  have hw : (Ell.shift σ P).toRingHom.comp (algebraMap (FF A K) (FF A R)) =
      (algebraMap (FF A K) (FF A R)).comp (Ell.shift β P).toRingHom := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · change Ell.shift σ P _ = algebraMap (FF A K) (FF A R) (Ell.shift β P _)
      rw [← IsScalarTower.algebraMap_apply,shift_over,← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply K R (FF A R),shift_over,hs,← IsScalarTower.algebraMap_apply]
    · rw [RingHom.comp_apply,h.x]
      have hg := congrArg Affine.Point.xCoord he
      rw [act_x,generic_x,change_x,act_x,generic_x] at hg
      exact hg
    · rw [RingHom.comp_apply,h.y]
      have hg := congrArg Affine.Point.yCoord he
      rw [act_y,generic_y,change_y,act_y,generic_y] at hg
      exact hg
  exact fun x => DFunLike.congr_fun hw x

end

/-! ## Invariance and restriction of branch loci -/

open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K R : Type} [Field F] [Field K] [Field R] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] [DecidableEq R]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)} {σ : Gal(R/F)}
    {P : A.toAffine.Point} {n j p b : ℕ} {X : (A⁄K).toAffine.Point}

abbrev branchSet (P : A.toAffine.Point) (β : Gal(K/F)) (X : (A⁄K).toAffine.Point) (n : ℕ) :=
  labels (fun i : Fin n => place (mark P β X i.val))

omit [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] in
theorem ring_pow (β : Gal(K/F)) (j : ℕ) : β.toRingEquiv^j = (β^j).toRingEquiv :=
  let f : Gal(K/F) →* (K ≃+* K) := ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  (map_pow f β j).symm

theorem mem_iff_of_stable {S : Type*} (f : S ≃ S) (T : Finset S)
    (h : ∀ x ∈ T, f x ∈ T) (V : S) : f V ∈ T ↔ V ∈ T := by
  refine ⟨fun hv => ?_,h V⟩
  have hg := (T.finite_toSet.injOn_iff_bijOn_of_mapsTo
    (show Set.MapsTo f (T : Set S) T from fun x hx => h x hx)).mp f.injective.injOn
  obtain ⟨W,hw,e⟩ := hg.surjOn hv
  exact f.injective e ▸ hw

omit [IsScalarTower F K R] in
theorem Rigid.stable {d : ℕ} (a : Rigid p b d n P β X) (i : ℕ) (V : Place K (FF A K)) :
    Place.equivOfRingEquiv (β.toRingEquiv^i) ((Ell.shift β P)^i) ((shift_over β P).pow i) V ∈
      branchSet P β X n ↔ V ∈ branchSet P β X n := by
  suffices ∀ h : Extends ((Ell.shift β P)^i) (β.toRingEquiv^i),
      Place.equivOfRingEquiv _ _ h V ∈ branchSet P β X n ↔ V ∈ branchSet P β X n from this _
  rw [shift_pow,ring_pow]
  intro h
  refine mem_iff_of_stable _ _ ?_ V
  exact (cycles_by_shift (β^i) (i • P) a.positive (mark P β X) (mark_period a.order a.period X)
    a.distinct (fun j => mark_add P β X j i) (m:=1) (fun _ _ => one_dvd _)).1

variable [Algebra (FF A K) (FF A R)] [Algebra K (FF A R)] [IsScalarTower K R (FF A R)]
    [IsScalarTower K (FF A K) (FF A R)]

theorem Canonical.marks_iff [FiniteDimensional (FF A K) (FF A R)] (h : Canonical A K R)
    (V : Place R (FF A R)) :
    V ∈ marks R P β X n ↔ V.restrict K (FF A K) ∈ branchSet P β X n := by
  rw [mem_labels,mem_labels]
  apply exists_congr
  intro i
  rw [eq_comm,eq_comm (a:=place (mark P β X i.val)),Place.restrict_eq_iff_isEquiv_comap,
    h,moved,change_transport]
  exact (changeField_place _ V _).symm

variable {U : Type} [Field U] [Algebra R U] [Algebra (FF A K) U]
    [Algebra (FF A R) U] [IsScalarTower R (FF A R) U] [IsScalarTower (FF A K) (FF A R) U]

theorem Canonical.lift (h : Canonical A K R)
    (hs : Extends σ.toRingEquiv β.toRingEquiv) {τ : U ≃+* U}
    (hr : Extends τ σ.toRingEquiv) (ht : Extends τ (Ell.shift β P)) :
    Extends τ (Ell.shift σ P) := by
  have he := h.shift hs P
  have hw : τ.toRingHom.comp (algebraMap (FF A R) U) =
      (algebraMap (FF A R) U).comp (Ell.shift σ P).toRingHom := by
    refine Affine.FunctionField.ringHom_ext (fun c => ?_) ?_ ?_
    · change τ (algebraMap (FF A R) U (algebraMap R _ _)) =
        algebraMap (FF A R) U (Ell.shift σ P (algebraMap R _ _))
      rw [← IsScalarTower.algebraMap_apply,hr,shift_over,← IsScalarTower.algebraMap_apply]
    · change τ (algebraMap (FF A R) U (A⁄R).toAffine.genericX) =
        algebraMap (FF A R) U (Ell.shift σ P (A⁄R).toAffine.genericX)
      rw [← h.x,← IsScalarTower.algebraMap_apply,ht,he,← IsScalarTower.algebraMap_apply]
    · change τ (algebraMap (FF A R) U (A⁄R).toAffine.genericY) =
        algebraMap (FF A R) U (Ell.shift σ P (A⁄R).toAffine.genericY)
      rw [← h.y,← IsScalarTower.algebraMap_apply,ht,he,← IsScalarTower.algebraMap_apply]
  exact fun x => DFunLike.congr_fun hw x

end

/-! ## Divisibility for geometric quotients of a finite arithmetic cover -/

open WeierstrassCurve AWC.Valued AWC.Curve TauCeti Module
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K R : Type} [Field F] [Field K] [Field R] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] [DecidableEq R]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)} {σ : Gal(R/F)}
    {P : A.toAffine.Point} {n j p b : ℕ} {X : (A⁄K).toAffine.Point}

open Arithmetic
variable {U : Type} [Field U] [Algebra K U] [Algebra (FF A K) U] [IsScalarTower K (FF A K) U]
    [FiniteDimensional (FF A K) U] [IsGalois (FF A K) U] [CharZero K]
    {τ : U ≃+* U} {G : Type*} [Group G] {M : Subgroup Gal(U/FF A K)}
    {φ : geometric K (FF A K) U →* G}

set_option maxHeartbeats 1000000 in
theorem Rigid.index (a : Rigid p b (Nat.card G) n P β X)
    (hc : CoreFree p G) (ha : Onto p (branchSet P β X n) φ)
    {h : Extends τ ((shift β P)^j)} {ht : Extends τ (β.toRingEquiv^j)}
    (hs : Chosen p M φ h ht) : p^((Nat.card G).factorization p + b) ∣ j*M.index := by
  have hU : IsFunctionField K U := (A⁄K).toAffine.isFunctionField.finite_extension
  let _ := hU.finiteDimensional_algebraicClosure
  obtain ⟨R,_,_,_,_,hf,hr⟩ := constants_exist K M
  let _ := Classical.decEq R
  let _ := Algebra.charZero_of_charZero K R
  let _ := ((algebraMap K R).comp (algebraMap F K)).toAlgebra
  let _ : IsScalarTower F K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ρ,hρ,he⟩ := hr.motion (h:=h) hs.normalizes ht
  rw [ring_pow] at he
  let σ : Gal(R/F) := AlgEquiv.ofCommutes ρ (fun c => by
      rw [IsScalarTower.algebraMap_apply F K R,he]
      exact congrArg (algebraMap K R) ((β^j).commutes c))
  have hσ : Extends σ.toRingEquiv (β^j).toRingEquiv := he
  obtain ⟨_,_,_,_,hg⟩ := square (K:=K) (R:=R) (U:=U)
    (B:=A⁄K) (D:=A⁄R) (A.map_baseChange (IsScalarTower.toAlgHom F K R))
  have hc' : Canonical A K R := hg
  let _ := ((algebraMap R (FF A R)).comp (algebraMap K R)).toAlgebra
  let _ : IsScalarTower K R (FF A R) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K (FF A K) (FF A R) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply K R (FF A R),hg]
    exact (changeField_const _ _).symm
  have hd := changeField_degree (B:=A⁄K) (D:=A⁄R) hc'.x
  let _ : FiniteDimensional (FF A K) (FF A R) :=
    FiniteDimensional.of_finrank_pos (hd.symm ▸ finrank_pos (R:=K) (M:=R))
  let _ := FiniteDimensional.right (FF A K) (FF A R) U
  let _ := IsGalois.tower_top_of_isGalois (FF A K) (FF A R) U
  have ht' : Extends τ (shift (β^j) (j • P)) := by rwa [← shift_pow]
  have he' := hc'.lift hσ (τ:=τ) hρ ht'
  have hj := generated_by_coords (B:=A⁄K) (D:=A⁄R) (U:=U) hc'.x hc'.y
  obtain ⟨hi,Y,_,_,_,_,_,_,η,hy,hyc,hyr,hbr,hη⟩ :=
    descended (A⁄R).toAffine.isFunctionField (hc'.marks_iff (P:=P) (β:=β) (X:=X) (n:=n))
      hc ha hs hr hj he'
  rw [hd] at hi
  have hr := a.exclude R j σ hσ Y hy hyc hyr hbr η hη
  rw [pow_add]
  refine (mul_dvd_mul (Nat.ordProj_dvd (Nat.card G) p) hr).trans ?_
  rw [mul_left_comm]
  exact mul_dvd_mul_left _ hi

variable [Finite G] [Fact p.Prime]

/-- The order of the image contributes its full p-part to every stable count. -/
theorem Rigid.dvd_card (a : Rigid p b (Nat.card G) n P β X) (hc : CoreFree p G)
    (hτ : Extends τ (shift β P)) {S : (geometric K (FF A K) U →* G) → Prop}
    (hs : Stable (shift β P) β.toRingEquiv S)
    (ho : ∀ φ, S φ → Onto p (branchSet P β X n) φ) :
    p^((Nat.card G).factorization p + b) ∣ Nat.card (Subtype S) := by
  let _ := finite_homs (geometric K (FF A K) U) G
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,a.positive,a.period⟩)
    a.positive a.order
  by_contra hd
  obtain ⟨φ,M,j,η,hη,ha,hsel,hj⟩ := hs.select (shift_over β P) hf hτ hd
  exact hj (a.index hc (ho _ ha) hsel)

theorem Rigid.divides (a : Rigid p b (Nat.card G) n P β X) (hc : CoreFree p G)
    (hτ : Extends τ (shift β P)) :
    p^((Nat.card G).factorization p + b) ∣ Nat.card (Presentations p (branchSet P β X n) U G) :=
  a.dvd_card hc hτ (admissible_stable (shift_over β P) a.stable) fun _ h => h.onto

end AWC.Ell
