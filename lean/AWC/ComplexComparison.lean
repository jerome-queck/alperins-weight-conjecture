module

public import AWC.GeometricCount
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Reduction to an elliptic curve over the complex numbers -/

@[expose] public section
noncomputable section
namespace AWC
open WeierstrassCurve Arithmetic Ell Curve TauCeti Cardinal IntermediateField
open scoped WeierstrassCurve
universe u
variable {K C : Type} [Field K] [Field C]

theorem complex_constants [CharZero K] (hk : #K = 𝔠) :
    ∃ _ : Algebra K ℂ, Algebra.IsAlgebraic K ℂ := by
  have ha := Valued.continuum_algebraic (AlgebraicClosure K) hk
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (K:=AlgebraicClosure K) (L:=ℂ) (ha.symm ▸ aleph0_lt_continuum)
    (Cardinal.eq.mp (ha.trans mk_complex.symm))
  let _ := (e.toRingHom.comp (algebraMap K (AlgebraicClosure K))).toAlgebra
  let f : AlgebraicClosure K →ₐ[K] ℂ := { e.toRingHom with commutes' := fun _ => rfl }
  refine ⟨inferInstance,⟨fun z => ?_⟩⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  exact ((Algebra.IsIntegral.isIntegral (R:=K) x).map f).isAlgebraic

theorem Ell.curve_compositum [Algebra K C] (A : WeierstrassCurve K)
    [Algebra A.toAffine.FunctionField (FF A C)]
    (ha : algebraMap A.toAffine.FunctionField (FF A C) =
      changeField (B:=A) (D:=A⁄C) (R:=C) rfl) :
    constantCompositum A.toAffine.FunctionField C (FF A C) = ⊤ := by
  let M := constantCompositum A.toAffine.FunctionField C (FF A C)
  let N : IntermediateField C (FF A C) := { M.toSubfield with
    algebraMap_mem' := algebraMap_mem_constantCompositum _ _ _ }
  have hn : C⟮(A⁄C).toAffine.genericX,(A⁄C).toAffine.genericY⟯ ≤ N := by
    apply adjoin_le_iff.mpr
    rintro _ (rfl|h)
    · have h := M.algebraMap_mem A.toAffine.genericX
      rw [ha] at h
      exact (changeField_x (B:=A) (D:=A⁄C) (R:=C) rfl) ▸ h
    rcases Set.mem_singleton_iff.mp h with rfl
    have h := M.algebraMap_mem A.toAffine.genericY
    rw [ha] at h
    exact (changeField_y (B:=A) (D:=A⁄C) (R:=C) rfl) ▸ h
  rw [Affine.adjoin_genericX_genericY_eq_top] at hn
  exact eq_top_iff.mpr fun x _ => hn (mem_top (x:=x))

def ComplexComparison : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G]
    (A : WeierstrassCurve ℂ) [A.IsElliptic] (Q : Fin n → A.toAffine.Point),
    0 < n → Function.Injective Q → (∀ i, Q i ≠ 0) →
    StableCount p G (labels (fun i => place (Q i))) (generatingCount p n G)

attribute [local instance 2000] Algebra.toSMul

theorem comparison_of_complex (h : ComplexComparison.{u}) : CoverComparison.{u} := by
  intro p n hp G _ _ K _ _ _ A _ Q θ hk hn hq hz ht
  obtain ⟨_,_⟩ := complex_constants hk
  let _ := Classical.decEq ℂ
  let B := A.toAffine.FunctionField
  let E := FF A ℂ
  let f : B →+* E := changeField (B:=A) (D:=A⁄ℂ) (R:=ℂ) rfl
  let _ := f.toAlgebra
  let _ := ((algebraMap ℂ E).comp (algebraMap K ℂ)).toAlgebra
  let _ : IsScalarTower K ℂ E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq fun c =>
    (changeField_const (B:=A) (D:=A⁄ℂ) (R:=ℂ) rfl c).symm
  have he := curve_compositum (C:=ℂ) A rfl
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) he
  have hh := h p n G (A⁄ℂ) (fun i => base ℂ (Q i)) hn (base_inj.comp hq)
    (fun i => base_ne.mpr (hz i))
  refine hh.realize (A⁄ℂ).toAffine.isFunctionField he ?_ ht
  intro W
  rw [mem_labels,mem_labels]
  apply exists_congr
  intro i
  rw [eq_comm,eq_comm (a:=place (Q i)),Place.restrict_eq_iff_isEquiv_comap]
  exact (changeField_place (B:=A) (D:=A⁄ℂ) (R:=ℂ) rfl W (Q i)).symm

theorem alperin_of_complex (h : ComplexComparison.{u}) : AlperinWeight.{u} :=
  alperin_of_comparison (comparison_of_complex h)

end AWC
