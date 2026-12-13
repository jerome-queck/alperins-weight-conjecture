module

public import Block.RootLift
public import AWC.SphereExistence

/-! # Realizing all weighted counts on one finite cover -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
variable {K C B E F : Type} [Field K] [Field C] [Field B] [Field E] [Field F]
    [Algebra K B] [Algebra K C] [Algebra K E] [Algebra B E] [Algebra C E]
    [IsScalarTower K B E] [IsScalarTower K C E]
    [IsAlgClosed C] [CharZero K] [Algebra.IsAlgebraic K C] [Algebra.IsIntegral B E]
    [Algebra C F] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E] [IsGalois F E]
    {T : Finset (Place K B)} {D : Finset (Place C E)} {θ : B ≃+* B} {β : K ≃+* K}
    {G R : Type u} [Group G] [Finite G] [CommRing R] [IsDomain R] [CharZero R]
    {w : MonoidAlgebra R G} {p m : ℕ} {z : K}
attribute [local instance 2000] Algebra.toSMul

set_option maxHeartbeats 1200000 in
theorem realize (h : Systems C F) (d : DoubleCover C F E)
    (he : constantCompositum B C E = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (ht : IsOfFinOrder θ) (hs : Extends θ β)
    (ht' : ∀ i : ℕ, ∀ P : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ T ↔ P ∈ T)
    (hz : orderOf z = Nat.card G) (hfix : ∀ i : ℕ, (β^i) z = z)
    (hw : Central w) (hp : Supported p w)
    (hl : LargeCovers C F (Double G × rootsOfUnity (2 * Nat.card G) C)) :
    Realized p D.card θ β T w := by
  let _ := Algebra.charZero_of_charZero K C
  let _ := Fintype.ofFinite G
  let _ : NeZero (2 * Nat.card G) := ⟨mul_ne_zero (by decide) Nat.card_pos.ne'⟩
  obtain ⟨L,_,_,_,_,_,_,_,_,_,_,_,r,v,a,ha,hr⟩ := h.saturate hl D
  obtain ⟨hg,hr'⟩ := separate ha.toLoops hr
  obtain ⟨χ,t,s⟩ := two_exists (V:=L) d.two
  obtain ⟨i,j,hij⟩ := two_labels (ha.totals d s d.top.finite_extension).1
  obtain ⟨ζ,hζ⟩ := lift_root (C:=C) Nat.card_pos.ne' hz
  obtain ⟨c,hc⟩ := tune_all d.base ha hr' hij ζ
  let _ := Algebra.charZero_of_charZero K B
  obtain ⟨U,V,_,_,_,_,_,_,_,_,_,_,_,_,_,_,τ,hτ,hv⟩ := capture_cover (E:=E) L ht
  let _ := ((algebraMap B U).comp (algebraMap K B)).toAlgebra
  let _ : IsScalarTower K B U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap E V).comp (algebraMap C E)).toAlgebra
  let _ : IsScalarTower C E V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap B V).comp (algebraMap K B)).toAlgebra
  let _ : IsScalarTower K B V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₃₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K B E V
  let _ := IsScalarTower.to₁₂₄ K C E V
  let _ := IsScalarTower.to₁₃₄ C E L V
  let _ := FiniteDimensional.right E L V
  let _ := IsGalois.tower_top_of_isGalois E L V
  have hv' := exchange he hv
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) hv'
  have hz' : orderOf (algebraMap K C z) = Nat.card G :=
    (orderOf_injective (algebraMap K C).toMonoidHom (algebraMap K C).injective z).trans hz
  obtain ⟨u,hu⟩ := all_subgroups he hv' hz' hd hj hw hp h d ha hg hζ hc hs ht' hfix
  exact ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,τ,u,hτ,hu⟩

end AWC.Block.Marked
