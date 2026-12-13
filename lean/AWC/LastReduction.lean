module

public import AWC.MixedField
public import AWC.ValuedClosure

/-! # Last residue fields under algebraic extension -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Polynomial
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w t : Valuation L Γ}

variable {S T : Type*} [Field S] [Field T] [Algebra S T]
    {v : Valuation K Γ} {r : Reduction v S} {s : Reduction w T}

theorem Prolongation.algebraic [Algebra.IsAlgebraic K L] (P : Prolongation r s) :
    Algebra.IsAlgebraic S T := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := s.hom_surjective y
  obtain ⟨g,hg,he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x.val
  obtain ⟨a,f,ha,rfl,_,hf⟩ := r.normalize hg
  rw [map_mul,aeval_C,mul_eq_zero] at he
  have ht := he.resolve_left ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha)
  have hz : (f.map P.inclusion).eval x = 0 := w.valuationSubring.subtype_injective
    (by rw [map_zero,P.eval_val];exact ht)
  exact ⟨_,hf,by rw [← P.eval_res,hz,map_zero]⟩

structure FinalResidue (S : Type*) [Field S] [Algebra S K] (v : Valuation K Γ)
    extends Reduction v S where
  bound : ∀ c, v (algebraMap S K c) ≤ 1
  constants : ∀ c, red (algebraMap S K c) = c

section
variable [Algebra S K]
theorem final_of_dense (S : Type*) [Field S] [Algebra S K] (v : Valuation K Γ)
    (h : ∀ c, v (algebraMap S K c) ≤ 1)
    (hs : ∀ x, v x ≤ 1 → ∃ c : S, v (x-algebraMap S K c) < 1) :
    Nonempty (FinalResidue S v) := by
  let r := Reduction.canonical v
  let f : S →+* Reduction.Residue v :=
    { toFun c := r.red (algebraMap S K c)
      map_one' := by rw [map_one,r.one]
      map_zero' := by rw [map_zero,r.at_zero]
      map_add' x y := by rw [map_add,r.add (h x) (h y)]
      map_mul' x y := by rw [map_mul,r.mul (h x) (h y)] }
  have hb : Bijective f := by
    refine ⟨f.injective,fun y => ?_⟩
    obtain ⟨x,hx,rfl⟩ := r.onto y
    obtain ⟨c,hc⟩ := hs x hx
    exact ⟨c,((r.eq hx (h c)).mpr hc).symm⟩
  let e := RingEquiv.ofBijective f hb
  exact ⟨r.change e.symm,h,fun c => e.symm_apply_apply c⟩

variable [Algebra S L] [IsScalarTower S K L]

theorem FinalResidue.extend [Algebra.IsAlgebraic K L] [IsAlgClosed S]
    (r : FinalResidue S v) (hw : ∀ x, w (algebraMap K L x) = v x) :
    Nonempty (FinalResidue S w) := by
  let s := Reduction.canonical w
  obtain ⟨f,hf⟩ := reduce_map r.toReduction s (algebraMap K L) hw
  let _ := f.toAlgebra
  have P : Prolongation r.toReduction s := ⟨hw,fun b hb => (hf _ hb).symm⟩
  let _ := P.algebraic
  let e := RingEquiv.ofBijective f (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := S))
  refine ⟨s.change e.symm,fun c => ?_,fun c => ?_⟩
  · rw [IsScalarTower.algebraMap_apply S K L,hw];exact r.bound c
  · change e.symm (s.red _) = c
    rw [IsScalarTower.algebraMap_apply S K L,← hf _ (r.bound c),r.constants]
    exact e.symm_apply_apply _

end
end AWC.Valued
