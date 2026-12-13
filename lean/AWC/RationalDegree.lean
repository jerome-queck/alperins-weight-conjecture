module

public import AWC.RationalImage

/-! # The power degree acquires one factor per independent variable -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped RatFunc
attribute [local instance] Polynomial.algebra


theorem rat_image (p s : ℕ) [ExpChar L p] [ExpChar (RatFunc L) p]
    (hf : (algebraMap K L).fieldRange = (iterateFrobenius L p s).fieldRange) :
    (iterateFrobenius (RatFunc L) p s).fieldRange =
      (K⟮RatFunc.X ^ (p^s)⟯.toSubfield.map (algebraMap (RatFunc K) (RatFunc L))) := by
  let f := algebraMap (RatFunc K) (RatFunc L)
  let q := iterateFrobenius (RatFunc L) p s
  let A := K⟮(RatFunc.X : RatFunc K) ^ (p^s)⟯
  have h₁ (c : L) : algebraMap L (RatFunc L) c ∈ (A.toSubfield.map f).comap q := by
    have hc : iterateFrobenius L p s c ∈ (algebraMap K L).fieldRange :=
      hf.symm ▸ (show _ ∈ (iterateFrobenius L p s).fieldRange from ⟨c,rfl⟩)
    obtain ⟨b,hb⟩ := hc
    exact ⟨_,A.algebraMap_mem b, by
      change algebraMap (RatFunc K) (RatFunc L) _ = iterateFrobenius (RatFunc L) p s _
      rw [map_rat_C,hb,RingHom.map_iterateFrobenius]⟩
  have h₂ (b : K) : algebraMap K (RatFunc K) b ∈ q.fieldRange.comap f := by
    have hb : algebraMap K L b ∈ (iterateFrobenius L p s).fieldRange := by rw [← hf]; exact ⟨_,rfl⟩
    obtain ⟨c,hc⟩ := hb
    exact ⟨algebraMap L (RatFunc L) c,by
      change iterateFrobenius (RatFunc L) p s _ = algebraMap (RatFunc K) (RatFunc L) _
      rw [map_rat_C,← hc,RingHom.map_iterateFrobenius]⟩
  refine le_antisymm ?_ (Subfield.map_le_iff_le_comap.mpr ?_)
  · have h : L⟮(RatFunc.X : RatFunc L)⟯ ≤ Subfield.toIntermediateField _ h₁ := by
      apply adjoin_simple_le_iff.mpr
      exact ⟨_,mem_adjoin_simple_self K _,by
        change algebraMap (RatFunc K) (RatFunc L) _ = iterateFrobenius (RatFunc L) p s _
        rw [map_pow,map_rat_X,iterateFrobenius_def]⟩
    rw [RatFunc.adjoin_X] at h
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : IntermediateField L (RatFunc L)) from trivial)
  · exact (adjoin_simple_le_iff (K := Subfield.toIntermediateField _ h₂)).mpr
      ⟨RatFunc.X, by
        change iterateFrobenius (RatFunc L) p s _ = algebraMap (RatFunc K) (RatFunc L) _
        rw [map_pow,map_rat_X,iterateFrobenius_def]⟩

theorem powerDegree_rat (L : Type*) [Field L] (p s : ℕ) [ExpChar L p] [ExpChar (RatFunc L) p]
    [FiniteDimensional (iterateFrobenius L p s).fieldRange L] :
    powerDegree (RatFunc L) p s = p^s * powerDegree L p s := by
  let k := (iterateFrobenius L p s).fieldRange
  have he : (algebraMap k L).fieldRange = k := by
    ext z
    exact ⟨fun ⟨c,hc⟩ => hc ▸ c.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  unfold powerDegree
  rw [rat_image p s he,image_rank,range_rank,RatFunc.finrank_ratFunc_ratFunc]
  exact congrArg (· * finrank k L) (TauCeti.RatFunc.finrank_adjoin_X_pow k _)

end AWC.Curve
