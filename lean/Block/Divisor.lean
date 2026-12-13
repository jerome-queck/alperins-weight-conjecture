module

public import Block.Descent
public import Block.ProductAction
public import Block.Values
public import AWC.RigidCount

/-! # Divisibility for every invariant class function -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open WeierstrassCurve AWC.Valued AWC.Ell
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K R : Type} [Field F] [Field K] [Field R] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [DecidableEq F] [DecidableEq K] [DecidableEq R]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)} {σ : Gal(R/F)}
    {P : A.toAffine.Point} {n j p b : ℕ} {X : (A⁄K).toAffine.Point}

open Arithmetic
variable {U : Type} [Field U] [Algebra K U] [Algebra (FF A K) U] [IsScalarTower K (FF A K) U]
    [FiniteDimensional (FF A K) U] [IsGalois (FF A K) U] [CharZero K]
    {τ : U ≃+* U} {G : Type u} [Group G] {M : Subgroup Gal(U/FF A K)}
    {φ : geometric K (FF A K) U →* G}

set_option maxHeartbeats 1000000 in
theorem index_bound (a : Rigid p b (Nat.card G) n P β X)
    (hc : CoreFree p G) (ha : Onto p (branchSet P β X n) φ)
    {h : Extends τ ((Ell.shift β P)^j)} {ht : Extends τ (β.toRingEquiv^j)}
    (hs : Chosen p M φ h ht) : p^b ∣ j*M.index := by
  have hU : IsFunctionField K U := (A⁄K).toAffine.isFunctionField.finite_extension
  let _ := hU.finiteDimensional_algebraicClosure
  obtain ⟨R,_,_,_,_,hf,hr⟩ := constants_exist K M
  let _ := Classical.decEq R
  let _ := Algebra.charZero_of_charZero K R
  let _ := ((algebraMap K R).comp (algebraMap F K)).toAlgebra
  let _ : IsScalarTower F K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ρ,hρ,he⟩ := hr.motion (h:=h) hs.normalizes ht
  rw [ring_pow] at he
  let σ : Gal(R/F) := {ρ with
    commutes' := fun c => by
      change ρ (algebraMap F R c) = _
      rw [IsScalarTower.algebraMap_apply F K R,he]
      exact congrArg (algebraMap K R) ((β^j).commutes c) }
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
  have ht' : Extends τ (Ell.shift (β^j) (j • P)) := by rwa [← shift_pow]
  have he' := hc'.lift hσ (τ:=τ) hρ ht'
  have hj := generated_by_coords (B:=A⁄K) (D:=A⁄R) (U:=U) hc'.x hc'.y
  obtain ⟨hi,Y,_,_,_,_,_,_,η,hy,hyc,hyr,hbr,hη⟩ :=
    descend (A⁄R).toAffine.isFunctionField (hc'.marks_iff (P:=P) (β:=β) (X:=X) (n:=n))
      hc ha hs hr hj he'
  rw [hd] at hi
  exact (a.exclude R j σ hσ Y hy hyc hyr hbr η hη).trans (mul_dvd_mul_left _ hi)

variable [Finite G] [Fact p.Prime]

variable {S : Type u} [CommRing S]

theorem divides (a : Rigid p b (Nat.card G) n P β X) (hc : CoreFree p G)
    (hτ : Extends τ (Ell.shift β P)) (v : (geometric K (FF A K) U →* G) → S)
    (hi : InvariantValue p (Ell.shift β P) β.toRingEquiv (branchSet P β X n) v) :
    let _ := finite_homs (geometric K (FF A K) U) G
    (p : S)^b ∣ tally (fun φ : {φ : geometric K (FF A K) U →* G //
      Onto p (branchSet P β X n) φ} => v φ.val) := by
  let _ := finite_homs (geometric K (FF A K) U) G
  have hf := shift_finite (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,a.positive,a.period⟩)
    a.positive a.order
  rw [← Nat.cast_pow]
  refine tally_dvd _ v fun y => ?_
  by_contra hd
  obtain ⟨φ,M,j,η,hη,ha,hs,hj⟩ := (hi y).select (shift_over β P) hf hτ hd
  exact hj (index_bound a hc ha.1 hs)

end AWC.Block.Marked
