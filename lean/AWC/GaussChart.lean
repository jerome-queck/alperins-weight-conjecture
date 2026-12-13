module

public import AWC.CoordinatePair
public import AWC.ChartMotion

/-! # The Gauss valuation with residue field the function field of the reduction -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve Polynomial AWC.Valued
open WeierstrassCurve.Affine (CoordinateRing)
open scoped Polynomial.Bivariate
variable {R S K Γ : Type*} [CommRing R] [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}

variable (q) (U : WeierstrassCurve v.valuationSubring)

theorem normal_value (p r : K[X]) (hn : value (U.map v.valuationSubring.subtype) p r ≠ 0) :
    ∃ (a : K) (b : U.toAffine.CoordinateRing), a ≠ 0 ∧ eval U q.hom b ≠ 0 ∧
      value (U.map v.valuationSubring.subtype) p r =
        algebraMap K _ a * eval U v.valuationSubring.subtype b := by
  have h : p ≠ 0 ∨ r ≠ 0 := by
    by_contra! he
    exact hn (by rw [he.1,he.2,value_zero])
  obtain ⟨a,F,G,ha,hf,hg,hs⟩ := q.normalize_pair h
  exact ⟨a,pair U F G,ha,by rw [eval_pair];exact value_ne _ hs,
    by rw [eval_pair,hf,hg,value_scale]⟩

def gauss : Chart q U.toAffine.CoordinateRing
    (U.map v.valuationSubring.subtype).toAffine.FunctionField (U.map q.hom).toAffine.FunctionField where
  inc := eval U v.valuationSubring.subtype
  ev := eval U q.hom
  inj := eval_inj U v.valuationSubring.subtype_injective
  scalar a ha := by
    refine ⟨pair U (C ⟨a,ha⟩) 0,?_,?_⟩ <;>
      simp only [eval_pair,map_C,Polynomial.map_zero,value,aeval_C,map_zero,zero_mul,add_zero] <;> rfl
  factors x := by
    by_cases hx : x = 0
    · exact ⟨0,1,1,by simp,by simp,by simp [hx]⟩
    obtain ⟨p,r,s,t,hd,rfl⟩ := fractions _ x
    have hu : value (U.map v.valuationSubring.subtype) p r ≠ 0 := by
      intro he;exact hx (by rw [he,zero_div])
    obtain ⟨a,b,_,hb,hb'⟩ := normal_value q U p r hu
    obtain ⟨d,c,_,hc,hc'⟩ := normal_value q U s t hd
    exact ⟨a/d,b,c,hb,hc,by rw [hb',hc',map_div₀,div_mul_div_comm]⟩
  covers x := by
    obtain ⟨p,r,s,t,hd,rfl⟩ := fractions _ x
    obtain ⟨p,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective p
    obtain ⟨r,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective r
    obtain ⟨s,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective s
    obtain ⟨t,rfl⟩ := Polynomial.map_surjective q.hom q.hom_surjective t
    exact ⟨pair U p r,pair U s t,by rw [eval_pair];exact hd,by rw [eval_pair,eval_pair]⟩

theorem at_pair (F G : (v.valuationSubring)[X]) :
    (gauss q U).At (value (U.map v.valuationSubring.subtype) (F.map v.valuationSubring.subtype)
      (G.map v.valuationSubring.subtype))
      (value (U.map q.hom) (F.map q.hom) (G.map q.hom)) := by
  rw [← eval_pair,← eval_pair]
  exact (gauss q U).at_inc _

theorem at_X :
    (gauss q U).At (U.map v.valuationSubring.subtype).toAffine.genericX
      (U.map q.hom).toAffine.genericX := by
  simpa [value] using at_pair q U X 0

theorem at_Y :
    (gauss q U).At (U.map v.valuationSubring.subtype).toAffine.genericY
      (U.map q.hom).toAffine.genericY := by
  simpa [value] using at_pair q U 0 1

end AWC.Ell
