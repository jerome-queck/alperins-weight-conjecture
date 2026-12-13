module

public import AWC.RationalImage
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Degree of an extension of the constants in a fixed coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField TauCeti
variable {F S E : Type*} [Field F] [Field S] [Field E]
  [Algebra F S] [Algebra S E] [Algebra F E] [IsScalarTower F S E]
  {x : E}

open scoped RatFunc
attribute [local instance] Polynomial.algebra
attribute [-instance] RatFunc.instSMulOfFractionRingPolynomial

set_option backward.isDefEq.respectTransparency false in
theorem degree_over_constant_subfield (F : Type*) [Field F]
    [Algebra F S] [Algebra F E] [IsScalarTower F S E] [FiniteDimensional F S]
    (hx : Transcendental S x) :
    finrank F⟮x⟯ E = finrank F S * finrank S⟮x⟯ E := by
  let _ := ratFuncAlgebraOfTranscendental hx
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := ((algebraMap (RatFunc S) E).comp (algebraMap (RatFunc F) (RatFunc S))).toAlgebra
  have _ : IsScalarTower (RatFunc F) (RatFunc S) E := IsScalarTower.of_algebraMap_eq (R := RatFunc F) (S := RatFunc S) (A := E) fun _ => rfl
  have _ : IsScalarTower F (RatFunc F) E := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply F S E,
      IsScalarTower.algebraMap_apply (RatFunc F) (RatFunc S) E,map_rat_C,
      ← IsScalarTower.algebraMap_apply S (RatFunc S) E]
  have hF : algebraMap (RatFunc F) E RatFunc.X = x := by
    rw [IsScalarTower.algebraMap_apply (RatFunc F) (RatFunc S) E,map_rat_X,
      algebraMap_ratFuncAlgebraOfTranscendental_X hx]
  have hf := finrank_adjoin_algebraMap_X (k := F) (F := E)
  have hs := finrank_adjoin_algebraMap_X (k := S) (F := E)
  rw [hF] at hf
  rw [algebraMap_ratFuncAlgebraOfTranscendental_X hx] at hs
  rw [hf,hs,← finrank_mul_finrank (RatFunc F) (RatFunc S) E,RatFunc.finrank_ratFunc_ratFunc]

end AWC.Curve
