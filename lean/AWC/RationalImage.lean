module

public import AWC.PowerDegree
public import TauCeti.FieldTheory.RatFunc.PowerTower

/-! # Changing constants in a rational function field -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped RatFunc
attribute [local instance] Polynomial.algebra


theorem map_rat_poly (f : Polynomial K) :
    algebraMap (RatFunc K) (RatFunc L) (algebraMap (Polynomial K) (RatFunc K) f) =
      algebraMap (Polynomial L) (RatFunc L) (f.map (algebraMap K L)) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (Polynomial L) (RatFunc L)]
  rfl

theorem map_rat_X :
    algebraMap (RatFunc K) (RatFunc L) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, map_rat_poly, Polynomial.map_X,RatFunc.algebraMap_X]

theorem map_rat_C (a : K) :
    algebraMap (RatFunc K) (RatFunc L) (algebraMap K (RatFunc K) a) =
      algebraMap L (RatFunc L) (algebraMap K L a) := by
  rw [RatFunc.algebraMap_eq_C,RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,map_rat_poly,
    Polynomial.map_C,RatFunc.algebraMap_C]

end AWC.Curve
