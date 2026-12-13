module

public import AWC.SphereFinite
public import TauCeti.RingTheory.Valuation.RootMonic
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Monic equations and their reduction -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

namespace Reduction
variable (r : Reduction v S)

def hom : v.valuationSubring →+* S where
  toFun x := r.red x.val
  map_zero' := r.at_zero
  map_one' := r.one
  map_mul' x y := r.mul x.property y.property
  map_add' x y := r.add x.property y.property

theorem hom_surjective : Surjective r.hom := by
  intro b
  obtain ⟨a,ha,he⟩ := r.onto b
  exact ⟨⟨a,ha⟩,he⟩

theorem lift_monic {g : S[X]} (hg : g.Monic) :
    ∃ f : (v.valuationSubring)[X], f.map r.hom = g ∧ f.natDegree = g.natDegree ∧ f.Monic :=
  lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr
    (fun _ => r.hom_surjective _)) hg

theorem splits_integer [IsAlgClosed K] {f : (v.valuationSubring)[X]} (hf : f.Monic) :
    f.Splits := by
  let i := v.valuationSubring.subtype
  apply Splits.of_splits_map_of_injective v.valuationSubring.subtype_injective (IsAlgClosed.splits _)
  intro x hx
  have he : v x ≤ 1 := by
    apply v.le_one_of_root_monic (hf.map i)
    · intro j _
      rw [coeff_map]
      exact (f.coeff j).property
    · exact (mem_roots (hf.map i).ne_zero).mp hx
  exact ⟨⟨x,he⟩,rfl⟩

theorem lift_root [IsAlgClosed K] {f : (v.valuationSubring)[X]} (hf : f.Monic)
    {b : S} (hb : (f.map r.hom).IsRoot b) :
    ∃ a : v.valuationSubring, f.IsRoot a ∧ r.hom a = b := by
  rw [← mem_roots (hf.map r.hom).ne_zero,(splits_integer hf).roots_map_of_ne_zero
    (hf.map r.hom).ne_zero,Multiset.mem_map] at hb
  obtain ⟨a,ha,e⟩ := hb
  exact ⟨a,(mem_roots hf.ne_zero).mp ha,e⟩

include r in
theorem algClosed [IsAlgClosed K] : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro g hm hi
  obtain ⟨f,hf,_,hm'⟩ := r.lift_monic hm
  have h : g.Splits := hf ▸ (splits_integer hm').map r.hom
  exact h.exists_eval_eq_zero (degree_pos_of_irreducible hi).ne'

end Reduction
end AWC.Valued
