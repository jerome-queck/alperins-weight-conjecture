module

public import AWC.SphereExistence
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
public import Mathlib.Algebra.Group.Shrink

/-! # The two statements over the complex rational function field suffice for Alperin -/

@[expose] public section
noncomputable section
namespace AWC
open WeierstrassCurve Arithmetic Ell Curve TauCeti Sheets
open scoped RatFunc
universe u

theorem Arithmetic.LargeCovers.transfer {G H : Type*} [Group G] [Group H]
    [Finite H] (e : G ≃* H) (h : LargeCovers ℂ (RatFunc ℂ) G) :
    LargeCovers ℂ (RatFunc ℂ) H := by
  intro S
  obtain ⟨T,M,_,_,_,_,_,_,hs,hu,hc⟩ := h S
  refine ⟨T,M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hs,hu,?_⟩
  rw [← Nat.card_congr e.toEquiv]
  let _ := finite_homs Gal(M/RatFunc ℂ) H
  apply hc.trans
  apply Nat.card_le_card_of_injective (fun φ : Gal(M/RatFunc ℂ) →* G => e.toMonoidHom.comp φ)
  exact fun φ ψ h => MonoidHom.ext fun x => e.injective (DFunLike.congr_fun h x)

def SphereExistence : Prop :=
  ∀ (W : Type) [Group W] [Finite W], LargeCovers ℂ (RatFunc ℂ) W

theorem SphereExistence.large (h : SphereExistence) (W : Type*) [Group W] [Finite W] :
    LargeCovers ℂ (RatFunc ℂ) W := by
  let e : Shrink.{0} W ≃* W := Shrink.mulEquiv
  let _ := Finite.of_injective e e.injective
  exact LargeCovers.transfer e (h _)

theorem elliptic_double (A : WeierstrassCurve ℂ) [A.IsElliptic] :
    DoubleCover ℂ (RatFunc ℂ) A.toAffine.FunctionField where
  base := IsFunctionField.ratFunc ℂ
  top := A.toAffine.isFunctionField
  base_exact := isIntegrallyClosedIn_ratFunc
  top_exact := A.toAffine.isIntegrallyClosedIn_functionField
  sphere := genus_ratFunc ℂ
  torus := A.toAffine.genus_functionField
  two := A.toAffine.finrank_functionField (RatFunc ℂ)

theorem complex_of_sphere (h : Systems ℂ (RatFunc ℂ)) (hl : SphereExistence) :
    ComplexComparison.{u} := by
  classical
  intro p n _ G _ _ A _ Q _ hq _
  let _ := Fintype.ofFinite G
  let d := elliptic_double A
  let _ : Algebra.IsQuadraticExtension (RatFunc ℂ) A.toAffine.FunctionField :=
    { finrank_eq_two' := d.two }
  let _ : IsGalois (RatFunc ℂ) A.toAffine.FunctionField := ⟨⟩
  let D := labels (fun i => place (Q i))
  have hc : D.card = n := by
    rw [show D = Finset.univ.image (place ∘ Q) from rfl,
      Finset.card_image_of_injective _ (place_inj.comp hq),Finset.card_univ,Fintype.card_fin]
  have hs := h.stable (p:=p) (D:=D) d (hl.large (Double G))
  rw [hc] at hs
  exact hs

theorem alperin_of_sphere (h : Systems ℂ (RatFunc ℂ)) (hl : SphereExistence) :
    AlperinWeight.{u} :=
  alperin_of_complex (complex_of_sphere h hl)

end AWC
