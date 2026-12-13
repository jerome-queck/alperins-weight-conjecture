module

public import AWC.UniversalResidue
public import AWC.ReduceAlong

/-! # Realising an arbitrary countable residue extension with unchanged values -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function IntermediateField Filter
universe u
variable {A : Type u} {Γ κ : Type*} [Field A] [Field κ]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation A Γ}


open scoped Hyper

theorem prescribe [IsAlgClosed A] [Countable Γ] [Countable κ] (r : Reduction v κ)
    (F : Type*) [Field F] [Countable F] [Algebra κ F] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra A K) (w : Valuation K Γ) (s : Reduction w F),
      Prolongation r s ∧ Spherical w ∧ Nonempty (K ↪ Hyper A) := by
  let _ := (Hyper.embed A).toAlgebra
  have _ := r.algClosed
  obtain ⟨f,hf⟩ := Hyper.embed_extension κ F
  let b := Hyper.residue r
  let a := Hyper.val v
  have ht (c : A) (_ : a (algebraMap A (Hyper A) c) ≤ 1) :
      b.red (algebraMap A (Hyper A) c) ∈ f.fieldRange := ⟨_,hf (r.red c)⟩
  obtain ⟨M,hm⟩ := maximal_admissible A b f.fieldRange
  have hu (x : M) : ∃ γ : Γ, Germ.const γ = a x.val := by
    obtain ⟨c,hc⟩ := (hm.prop x.val x.property).value
    exact ⟨v c,(Hyper.val_const v c).symm.trans hc⟩
  obtain ⟨w,hw⟩ := Hyper.standard (a.comap M.val.toRingHom) hu
  have hv (x : M) : w x ≤ 1 ↔ a x.val ≤ 1 := by
    rw [← Germ.const_le_iff (l := U),hw]
    rfl
  have hv' (x : M) : w x < 1 ↔ a x.val < 1 := by
    rw [← Germ.const_lt_iff (φ := hyperfilter ℕ),hw]
    rfl
  have ho (y : F) : ∃ x : M, w x ≤ 1 ∧ b.red x.val = f y := by
    obtain ⟨x,hx,he⟩ := residue_onto ht hm ⟨f y,y,rfl⟩
    exact ⟨x,(hv x).mpr hx,he⟩
  obtain ⟨s,hs⟩ := b.pullback f hv hv'
    (fun x hx => (hm.prop x.val x.property).residue ht ((hv x).mp hx)) ho
  have he (c : A) : w (algebraMap A M c) = v c :=
    Germ.const_inj.mp ((hw _).trans (Hyper.val_const v _))
  refine ⟨M,inferInstance,inferInstance,w,s,⟨he,fun c hc => f.injective ?_⟩,
    Hyper.prescribed_spherical hm hw,⟨⟨Subtype.val,Subtype.val_injective⟩⟩⟩
  rw [hs _ ((he c).trans_le hc),hf]
  rfl

end AWC.Valued
