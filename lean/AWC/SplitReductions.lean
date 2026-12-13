module

public import AWC.SphericalCardinal
public import Mathlib.FieldTheory.PrimitiveElement

/-! # Distinct roots after reduction control the Galois action -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Polynomial
variable {K L S T Γ : Type*} [Field K] [Field L] [Algebra K L]
    [Field S] [Field T] [Algebra S T]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}
    {r : Reduction v S} {s : Reduction w T}
namespace Prolongation
variable (P : Prolongation r s) {q : (v.valuationSubring)[X]}

theorem val_poly (q : (v.valuationSubring)[X]) :
    (q.map P.inclusion).map w.valuationSubring.subtype =
      (q.map v.valuationSubring.subtype).map (algebraMap K L) := by
  rw [map_map,map_map,P.incl_val]

theorem res_poly (q : (v.valuationSubring)[X]) :
    (q.map P.inclusion).map s.hom =
      (q.map r.hom).map (algebraMap S T) := by
  rw [map_map,map_map,P.incl_res]

theorem splits_integral (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits) :
    (q.map P.inclusion).Splits := by
  rw [← P.val_poly] at h
  apply Splits.of_splits_map_of_injective w.valuationSubring.subtype_injective h
  intro x hx
  have he : w x ≤ 1 := by
    apply w.le_one_of_root_monic ((hm.map P.inclusion).map w.valuationSubring.subtype)
    · intro i _
      rw [coeff_map]
      exact ((q.map P.inclusion).coeff i).property
    · exact (mem_roots ((hm.map P.inclusion).map _).ne_zero).mp hx
  exact ⟨⟨x,he⟩,rfl⟩

include P in
theorem splits_residue (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits) :
    ((q.map r.hom).map (algebraMap S T)).Splits := by
  rw [← P.res_poly]
  exact (P.splits_integral hm h).map _

theorem acts_on_roots (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits)
    (hs : (q.map r.hom).Separable) (g : Gal(L/K)) (hg : Preserves w g)
    (ha : ∀ y ∈ (q.map r.hom).rootSet T, P.act hg y = y)
    {x : L} (hx : x ∈ (q.map v.valuationSubring.subtype).rootSet L) : g x = x := by
  let f := q.map P.inclusion
  have hf := hm.map P.inclusion
  have hd := nodup_roots (Separable.map (f := algebraMap S T) hs)
  rw [← P.res_poly,(P.splits_integral hm h).roots_map_of_ne_zero (hf.map _).ne_zero] at hd
  have hv : ∀ z : L, z ∈ (q.map v.valuationSubring.subtype).rootSet L →
      ∃ b : w.valuationSubring, b ∈ f.roots ∧ b.val = z := by
    intro z hz
    have ht := mem_aroots.mpr (mem_rootSet.mp hz)
    rw [aroots,← P.val_poly,(P.splits_integral hm h).roots_map_of_ne_zero (hf.map _).ne_zero,
      Multiset.mem_map] at ht
    exact ht
  obtain ⟨a,haa,rfl⟩ := hv x hx
  obtain ⟨b,hb,he⟩ := hv (g a.val) (mem_rootSet.mpr ⟨(hm.map _).ne_zero,by
    rw [aeval_algHom_apply,(mem_rootSet.mp hx).2,map_zero]⟩)
  have ht : s.hom a ∈ (q.map r.hom).rootSet T := by
    apply mem_rootSet.mpr
    rw [← P.eval_res,show f.eval a = 0 from (mem_roots hf.ne_zero).mp haa,map_zero]
    exact ⟨(hm.map _).ne_zero,rfl⟩
  have he' : s.hom b = s.hom a := by
    change s.red b.val = s.red a.val
    rw [he,← P.act_red hg a.property]
    exact ha _ ht
  exact he.symm.trans (congrArg Subtype.val (Multiset.inj_on_of_nodup_map hd b hb a haa he'))

end Prolongation
end AWC.Valued
