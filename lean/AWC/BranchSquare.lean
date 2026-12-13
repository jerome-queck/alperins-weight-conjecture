module

public import AWC.ShiftSquare
public import AWC.Rigid
public import AWC.DescendBranching

/-! # Invariance and restriction of branch loci -/

@[expose] public section
noncomputable section
namespace AWC.Ell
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

end AWC.Ell
