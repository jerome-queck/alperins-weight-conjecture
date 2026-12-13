module

public import AWC.Unramified

/-! # Lifting finite Galois extensions and automorphisms from the residue field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Polynomial
universe u
variable {K : Type u} {S Γ : Type*} [Field K] [Field S]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem galois_lift [CharZero K] (r : Reduction v S)
    (hs : Spherical v) (ho : Surjective v) (hr : RootClosed v)
    (F : Type*) [Field F] [Algebra S F] [FiniteDimensional S F] [IsGalois S F] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (w : Valuation L Γ) (t : Reduction w F)
      (P : Prolongation r t), Bijective (P.action (P.preserves hs ho)) := by
  obtain ⟨b,hb⟩ := Field.exists_primitive_element S F
  have hI := Algebra.IsIntegral.isIntegral (R := S) b
  obtain ⟨q,hq,_,hm⟩ := r.lift_monic (minpoly.monic hI)
  let g := q.map v.valuationSubring.subtype
  let L := g.SplittingField
  have _ : IsGalois K L := ⟨⟩
  obtain ⟨w,hw⟩ := extend v hr L
  let s := Reduction.canonical w
  let T := Reduction.Residue w
  obtain ⟨i,hi⟩ := reduce_map r s (algebraMap K L) hw
  let _ := i.toAlgebra
  have P : Prolongation r s := ⟨hw,fun a ha => (hi a ha).symm⟩
  have hsep : (q.map r.hom).Separable := by
    rw [hq]
    exact Algebra.IsSeparable.isSeparable S b
  have _ : IsSplittingField S T (q.map r.hom) := (P.unramified hs ho hm hsep).1
  have _ : IsSplittingField S F (q.map r.hom) := by
    rw [hq,isSplittingField_iff_intermediateField]
    refine ⟨IsGalois.splits S b,top_unique ?_⟩
    rw [← hb]
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin _ _ (mem_rootSet.mpr
        ⟨minpoly.ne_zero hI,minpoly.aeval S b⟩))
  let e : T ≃ₐ[S] F := (IsSplittingField.algEquiv T (q.map r.hom)).trans
    (IsSplittingField.algEquiv F (q.map r.hom)).symm
  let t := s.change e.toRingEquiv
  have Q : Prolongation r t := by
    refine ⟨hw,fun a ha => ?_⟩
    change e (s.red (algebraMap K L a)) = _
    rw [P.restrict _ ha,e.commutes]
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,w,t,Q,
    (Q.unramified hs ho hm hsep).2⟩

end AWC.Valued
