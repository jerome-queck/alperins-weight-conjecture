-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Frames

/-! # Summing an invariant weight over its level sets -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked

section
open scoped Classical
universe u
variable {R X : Type*} [CommRing R] [Finite X] {n : ℕ}

theorem tally_dvd (P : X → Prop) (v : X → R)
    (h : ∀ y : R, n ∣ Nat.card {x // P x ∧ v x = y}) :
    (n : R) ∣ tally (fun x : Subtype P => v x.val) := by
  let _ := Fintype.ofFinite X
  rw [tally_subtype,tally_sum,← Finset.sum_filter]
  let S := Finset.univ.filter P
  rw [← Finset.sum_fiberwise_of_maps_to (g:=v) (s:=S) (t:=S.image v)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.dvd_sum
  intro y _
  rw [Finset.sum_congr rfl (g:=fun _ => y) (fun i hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_const,nsmul_eq_mul]
  apply dvd_mul_of_dvd_left
  have hy := h y
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hy
  unfold S
  rw [Finset.filter_filter]
  exact Nat.cast_dvd_cast hy

end

/-! ## Divisibility for every invariant class function -/

open TauCeti AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open WeierstrassCurve AWC.Ell
open scoped WeierstrassCurve
attribute [local instance 2000] Algebra.toSMul
variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K]
    {A : WeierstrassCurve F} [A.IsElliptic] {β : Gal(K/F)}
    {P : A.toAffine.Point} {n p b : ℕ} {X : (A⁄K).toAffine.Point}

variable {U : Type} [Field U] [Algebra K U] [Algebra (FF A K) U] [IsScalarTower K (FF A K) U]
    [FiniteDimensional (FF A K) U] [IsGalois (FF A K) U] [CharZero K]
    {τ : U ≃+* U} {G : Type u} [Group G] [Finite G] [Fact p.Prime]
    {S : Type u} [CommRing S]

theorem divides (a : Rigid p b (Nat.card G) n P β X) (hc : CoreFree p G)
    (hτ : Extends τ (Ell.shift β P)) (v : (geometric K (FF A K) U →* G) → S)
    (hi : InvariantValue p (Ell.shift β P) β.toRingEquiv (branchSet P β X n) v) :
    let _ := finite_homs (geometric K (FF A K) U) G
    (p : S)^((Nat.card G).factorization p + b) ∣ tally (fun φ : {φ : geometric K (FF A K) U →* G //
      Onto p (branchSet P β X n) φ} => v φ.val) := by
  let _ := finite_homs (geometric K (FF A K) U) G
  rw [← Nat.cast_pow]
  exact tally_dvd _ v fun y => a.dvd_card hc hτ (hi y) fun _ h => h.1

end AWC.Block.Marked
