-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.HyperBalls
public import AWC.UnitTimes

/-! # Prescribing the residue subfield without enlarging the value group -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Function IntermediateField
variable {K L Γ T : Type*} [Field K] [Field L] [Field T] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {s : Reduction w T} {H : Subfield T}

theorem UnitTimes.base (s : Reduction w T) (H : Subfield T) (b : K) :
    UnitTimes K s H (algebraMap K L b) :=
  ⟨b,1,map_one _,by rw [s.one]; exact H.one_mem,(mul_one _).symm⟩

theorem UnitTimes.value {z : L} (h : UnitTimes K s H z) :
    ∃ b : K, w (algebraMap K L b) = w z := by
  obtain ⟨b,u,hu,_,rfl⟩ := h
  exact ⟨b,by rw [map_mul,hu,mul_one]⟩

theorem UnitTimes.residue {z : L} (h : UnitTimes K s H z)
    (ht : ∀ c : K, w (algebraMap K L c) ≤ 1 → s.red (algebraMap K L c) ∈ H)
    (hz : w z ≤ 1) : s.red z ∈ H := by
  obtain ⟨b,u,hu,hb,rfl⟩ := h
  rw [map_mul,hu,mul_one] at hz
  rw [s.mul hz hu.le]
  exact H.mul_mem (ht _ hz) hb

def Admissible (s : Reduction w T) (H : Subfield T) (M : IntermediateField K L) : Prop :=
  ∀ z ∈ M, UnitTimes K s H z

theorem Admissible.trans {M : IntermediateField K L} (h : Admissible s H M)
    {z : L} (hz : UnitTimes M s H z) : UnitTimes K s H z := by
  obtain ⟨a,u,hu,hu',rfl⟩ := hz
  obtain ⟨b,v,hv,hv',hb⟩ := h a.val a.property
  refine ⟨b,v*u,by rw [map_mul,hv,hu,one_mul],?_,?_⟩
  · rw [s.mul hv.le hu.le];exact H.mul_mem hv' hu'
  · change a.val * u = _
    rw [hb,mul_assoc]

theorem maximal_admissible (K : Type*) [Field K] [Algebra K L] (s : Reduction w T)
    (H : Subfield T) : ∃ M : IntermediateField K L, Maximal (Admissible s H) M := by
  have hbot : Admissible s H (⊥ : IntermediateField K L) := by
    intro z hz
    obtain ⟨b,rfl⟩ := mem_bot.mp hz
    exact UnitTimes.base s H b
  suffices ∃ M : IntermediateField K L, ⊥ ≤ M ∧ Maximal (Admissible s H) M from
    this.imp (fun _ => And.right)
  apply zorn_le_nonempty₀ {M | Admissible s H M} _ ⊥ hbot
  intro c hc h x hx
  let _ : Nonempty c := ⟨⟨x,hx⟩⟩
  let t : c → IntermediateField K L := Subtype.val
  have hd : Directed (· ≤ ·) t := fun i j => by
    obtain ⟨k,hk,hi,hj⟩ := h.directedOn _ i.property _ j.property
    exact ⟨⟨k,hk⟩,hi,hj⟩
  refine ⟨⨆ i, t i,?_,fun N hN => le_iSup t ⟨N,hN⟩⟩
  intro z hz
  change z ∈ (↑(⨆ i, t i) : Set L) at hz
  rw [coe_iSup_of_directed hd] at hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  exact (show Admissible s H i.val from hc i.property) z hi

theorem residue_onto [IsAlgClosed L] {M : IntermediateField K L}
    (ht : ∀ c : K, w (algebraMap K L c) ≤ 1 → s.red (algebraMap K L c) ∈ H)
    (hm : Maximal (Admissible s H) M) (b : H) :
    ∃ x : M, w x.val ≤ 1 ∧ s.red x.val = b.val := by
  let v := w.comap M.val.toRingHom
  let r := Reduction.canonical v
  obtain ⟨f,hf⟩ := reduce_map r s (algebraMap M L) (fun _ => rfl)
  let _ := f.toAlgebra
  have P : Prolongation r s := ⟨fun _ => rfl,fun c hc => (hf c hc).symm⟩
  have hs (a : Reduction.Residue v) : algebraMap (Reduction.Residue v) T a ∈ H := by
    obtain ⟨x,hx,rfl⟩ := r.onto a
    rw [← P.restrict _ hx]
    exact (hm.prop x.val x.property).residue ht hx
  obtain ⟨x,hx,he⟩ := P.factor_extension hs b.property
  let N := M⟮x.val⟯.restrictScalars K
  have hn : Admissible s H N := by
    intro z hz
    by_cases h₀ : z = 0
    · simpa [h₀] using UnitTimes.base s H (0:K)
    exact hm.prop.trans (he z hz h₀)
  have hle : N ≤ M := hm.le_of_ge hn fun z hz =>
    M⟮x.val⟯.algebraMap_mem (⟨z,hz⟩ : M)
  exact ⟨⟨x.val,hle (mem_adjoin_simple_self M x.val)⟩,x.property,hx⟩

end

/-! ## The residue field of a valued ultrapower -/

open Filter IntermediateField
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]

namespace Hyper
variable {S : Type*} [Field S] {v : Valuation K Γ}

def residue (r : Reduction v S) : Reduction (val v) (Hyper S) where
  red := Germ.map r.red
  add {x y} := by
    induction x using Germ.inductionOn with
    | h a =>
      induction y using Germ.inductionOn with
      | h b =>
        intro ha hb
        exact Germ.coe_eq.mpr (((Germ.coe_le.mp ha).and (Germ.coe_le.mp hb)).mono
          fun _ h => r.add h.1 h.2)
  mul {x y} := by
    induction x using Germ.inductionOn with
    | h a =>
      induction y using Germ.inductionOn with
      | h b =>
        intro ha hb
        exact Germ.coe_eq.mpr (((Germ.coe_le.mp ha).and (Germ.coe_le.mp hb)).mono
          fun _ h => r.mul h.1 h.2)
  zero {x} := by
    induction x using Germ.inductionOn with
    | h a =>
      intro ha
      have he := Germ.coe_le.mp ha
      exact ⟨fun h => Germ.coe_lt.mpr ((he.and (Germ.coe_eq.mp h)).mono
        fun _ e => (r.zero e.1).mp e.2),
        fun h => Germ.coe_eq.mpr ((Germ.coe_lt.mp h).mono fun _ e => (r.zero e.le).mpr e)⟩
  one := congrArg (Germ.const (l := U)) r.one
  onto y := by
    obtain ⟨b,rfl⟩ := repr y
    choose a ha he using fun i => r.onto (b i)
    exact ⟨a,Germ.coe_le.mpr (Eventually.of_forall ha),Germ.coe_eq.mpr (Eventually.of_forall he)⟩

end Hyper

end AWC.Valued
