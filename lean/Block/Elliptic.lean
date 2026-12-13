module

public import Block.Realization
public import AWC.Theorem

/-! # Comparison on an elliptic curve over a characteristic-zero field -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open WeierstrassCurve Ell Cardinal AWC.Sheets
open scoped WeierstrassCurve RatFunc
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    {A : WeierstrassCurve K} [A.IsElliptic] {n p : ℕ} {z : K}
    {θ : A.toAffine.FunctionField ≃+* A.toAffine.FunctionField} {β : K ≃+* K}
    {G R : Type u} [Group G] [Finite G] [CommRing R] [IsDomain R] [CharZero R]
    {w : MonoidAlgebra R G}

attribute [local instance 2000] Algebra.toSMul

set_option maxHeartbeats 1000000 in
theorem elliptic (hk : #K = 𝔠) (Q : Fin n → A.toAffine.Point) (hq : Injective Q)
    (ht : IsOfFinOrder θ) (hs : Extends θ β)
    (ht' : ∀ i : ℕ, ∀ P : Place K A.toAffine.FunctionField,
      Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ labels (fun i => place (Q i)) ↔
      P ∈ labels (fun i => place (Q i)))
    (hz : orderOf z = Nat.card G) (hfix : ∀ i : ℕ, (β^i) z = z)
    (hw : Central w) (hp : Supported p w) :
    Realized p n θ β (labels (fun i => place (Q i))) w := by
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
  let D := labels (fun i => place (base ℂ (Q i)))
  let T := labels (fun i => place (Q i))
  have hc : D.card = n := by
    rw [show D = Finset.univ.image (place ∘ (base ℂ ∘ Q)) from rfl,
      Finset.card_image_of_injective _ (place_inj.comp (base_inj.comp hq)),Finset.card_univ,
      Fintype.card_fin]
  have hr (W : Place ℂ E) (i : Fin n) :
      place (base ℂ (Q i)) = W ↔ place (Q i) = W.restrict K B := by
    rw [eq_comm,eq_comm (a:=place (Q i)),Place.restrict_eq_iff_isEquiv_comap]
    exact (changeField_place (B:=A) (D:=A⁄ℂ) (R:=ℂ) rfl W (Q i)).symm
  have hd (W : Place ℂ E) : W ∈ D ↔ W.restrict K B ∈ T := by
    rw [mem_labels,mem_labels];exact exists_congr (hr W)
  have hj : Set.BijOn (fun W => Place.restrict K B W) (D : Set (Place ℂ E)) T := by
    refine ⟨fun W => (hd W).mp,?_,?_⟩
    · intro W hW W' _ hw'
      obtain ⟨i,hi⟩ := mem_labels.mp hW
      exact hi.symm.trans ((hr _ _).mpr (((hr _ _).mp hi).trans hw'))
    intro P hP
    obtain ⟨i,rfl⟩ := mem_labels.mp hP
    exact ⟨_,mem_labels.mpr ⟨i,rfl⟩,((hr _ i).mp rfl).symm⟩
  let _ := Fintype.ofFinite G
  let _ : NeZero (2 * Nat.card G) := ⟨mul_ne_zero (by decide) Nat.card_pos.ne'⟩
  let d := elliptic_double (A⁄ℂ)
  let _ : Algebra.IsQuadraticExtension (RatFunc ℂ) E := { finrank_eq_two' := d.two }
  let _ : IsGalois (RatFunc ℂ) E := ⟨⟩
  have h := realize Sphere.systems d he hd hj ht hs ht' hz hfix hw hp (sphere_existence.large _)
  rw [hc] at h
  exact h

end AWC.Block.Marked
