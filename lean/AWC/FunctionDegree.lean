module

public import AWC.RationalDegree
public import AWC.PoleDimension
public import TauCeti.FieldTheory.FunctionField.Basic

/-! # Frobenius degrees over arbitrary constants of finite power degree -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]


theorem powerDegree_function (h : TauCeti.IsFunctionField K L)
    (p s : ℕ) [ExpChar K p] [ExpChar L p] [FiniteDimensional (iterateFrobenius K p s).fieldRange K] :
    powerDegree L p s = p^s * powerDegree K p s := by
  obtain ⟨x,hx⟩ := h.exists_transcendental
  let f := K⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  let _ := f.toAlgebra
  let _ : IsScalarTower K (RatFunc K) L := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let _ := TauCeti.isFunctionField_iff_functionField.mp h
  let _ : ExpChar (RatFunc K) p := expChar_of_injective_algebraMap
    (algebraMap K (RatFunc K)).injective p
  rw [powerDegree_finite (RatFunc K) L p s,powerDegree_rat]

def Power.standard (K L : Type*) [Field K] [Field L] [Algebra K L]
    (p s : ℕ) [ExpChar K p] [ExpChar L p] :
    Power K (iterateFrobenius K p s).fieldRange L where
  σ := RingEquiv.ofBijective _ (iterateFrobenius K p s).rangeRestrictField_bijective
  q := iterateFrobenius L p s
  compat a x := by
    rw [Algebra.smul_def,map_mul, ← RingHom.map_iterateFrobenius]
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply (iterateFrobenius K p s).fieldRange K L]
    rfl

theorem powerDegree_pos (h : TauCeti.IsFunctionField K L)
    (p s : ℕ) [ExpChar K p] [ExpChar L p]
    [FiniteDimensional (iterateFrobenius K p s).fieldRange K] :
    FiniteDimensional (iterateFrobenius L p s).fieldRange L := by
  apply Module.finite_of_finrank_pos
  change 0 < powerDegree L p s
  rw [powerDegree_function h]
  exact mul_pos (pow_pos (expChar_pos K p) _) finrank_pos

end AWC.Curve
