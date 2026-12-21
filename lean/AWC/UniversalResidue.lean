-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.StandardValues
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Embedding a countable field extension in the residue ultrapower -/

@[expose] public section
noncomputable section
namespace AWC.Valued.Hyper
open Filter Cardinal Function

theorem uncountable (K : Type*) [Field K] [Infinite K] : Uncountable (Hyper K) := by
  classical
  rw [← not_countable_iff]
  intro h
  obtain ⟨f,hf⟩ := exists_surjective_nat (Hyper K)
  choose a ha using fun i => repr (f i)
  have hd (k : ℕ) : ∀ᶠ n in U, ∃ x : K, ∀ i < k, x ≠ a i n := by
    apply Eventually.of_forall
    intro n
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset
      ((Finset.range k).image (fun i => a i n))
    exact ⟨x,fun i hi e => hx (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,e.symm⟩)⟩
  obtain ⟨x,hx⟩ := diagonal (fun i n x => x ≠ a i n) hd
  obtain ⟨i,hi⟩ := hf x
  obtain ⟨n,hn,he⟩ := ((hx i).and (Germ.coe_eq.mp ((ha i).trans hi))).exists
  exact hn he.symm

theorem embed_extension (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Countable K] [Countable L] [IsAlgClosed K] :
    ∃ f : L →+* Hyper K, ∀ b : K, f (algebraMap K L b) = embed K b := by
  let _ := (embed K).toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K (Hyper K)
  have hi : Infinite t := by
    have hlt := aleph0_lt_mk_iff.mpr (uncountable K)
    have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
      ht mk_le_aleph0 hlt
    exact aleph0_le_mk_iff.mp (he ▸ hlt.le)
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat s
  let i := Infinite.natEmbedding t
  have ht' := ht.1.comp (i ∘ j) (i.injective.comp hj)
  let B := Algebra.adjoin K (Set.range (Subtype.val : s → L))
  let g : B →ₐ[K] Hyper K :=
    (MvPolynomial.aeval (Subtype.val ∘ i ∘ j)).comp hs.1.aevalEquiv.symm.toAlgHom
  let _ := g.toRingHom.toAlgebra
  have hi' : Module.IsTorsionFree B (Hyper K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (fun _ _ e => hs.1.aevalEquiv.symm.injective (ht' e))
  have ha : Algebra.IsAlgebraic B L := hs.isAlgebraic
  let f : L →ₐ[B] Hyper K := IsAlgClosed.lift
  refine ⟨f.toRingHom,fun b => ?_⟩
  change f (algebraMap B L (algebraMap K B b)) = _
  rw [f.commutes]
  exact g.commutes b

end AWC.Valued.Hyper
