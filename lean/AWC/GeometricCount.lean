-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CoverCount
public import Mathlib.FieldTheory.Normal.Closure
public import AWC.CoverComparison

/-! # Capturing a prescribed element in a normal extension carrying a symmetry -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]

section
open AWC.Curve
variable {Ω : Type} [Field Ω] [Algebra B Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic B Ω]

theorem fixed_base [CharZero B] {θ : B ≃+* B} (ht : IsOfFinOrder θ) :
    ∃ (D : Type) (_ : Field D) (_ : CharZero D) (_ : Algebra D B)
        (_ : FiniteDimensional D B) (_ : IsGalois D B) (f : Gal(B/D)),
      f.toRingEquiv = θ := by
  let H := Subgroup.zpowers θ
  let _ : Finite H := ht.finite_zpowers
  let D := FixedPoints.subfield H B
  let f : Gal(B/D) := AlgEquiv.ofCommutes θ (fun c => c.property (⟨θ,Subgroup.mem_zpowers θ⟩ : H))
  exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,
    IsGalois.of_fixed_field B H,f,rfl⟩

theorem normal_over_base (D : Type) [Field D] [CharZero D] [Algebra D B]
    [FiniteDimensional D B] [IsGalois D B] (f : Gal(B/D)) (y : Ω) :
    ∃ (U : Type) (_ : Field U) (_ : Algebra B U) (_ : Algebra U Ω) (_ : IsScalarTower B U Ω)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U),
      Extends τ f.toRingEquiv ∧ y ∈ Set.range (algebraMap U Ω) := by
  let _ := ((algebraMap B Ω).comp (algebraMap D B)).toAlgebra
  let _ : IsScalarTower D B Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure D Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans D B Ω⟩
  let L := B⟮y⟯
  let _ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R:=B) y)
  let _ := FiniteDimensional.trans D B L
  let U := normalClosure D L Ω
  let _ := ((algebraMap L U).comp (algebraMap B L)).toAlgebra
  let _ : IsScalarTower B L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ D B L U
  let _ := IsScalarTower.to₁₃₄ B L U Ω
  let _ := FiniteDimensional.right D B U
  let _ : IsGalois D U := ⟨⟩
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (K₁:=B) (F:=D) U f
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    IsGalois.tower_top_of_isGalois D B U,g.toRingEquiv,?_,?_⟩
  · intro c
    exact (g.restrictNormal_commutes B c).symm.trans
      (congrArg (algebraMap B U) (DFunLike.congr_fun hg c))
  exact ⟨algebraMap L U ⟨y,mem_adjoin_simple_self _ _⟩,by
    rw [← IsScalarTower.algebraMap_apply];rfl⟩

theorem capture [CharZero B] {θ : B ≃+* B} (ht : IsOfFinOrder θ) (y : Ω) :
    ∃ (U : Type) (_ : Field U) (_ : Algebra B U) (_ : Algebra U Ω) (_ : IsScalarTower B U Ω)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U),
      Extends τ θ ∧ y ∈ Set.range (algebraMap U Ω) := by
  obtain ⟨D,_,_,_,_,_,f,rfl⟩ := fixed_base ht
  exact normal_over_base D f y

end

/-! ## The finite extension generated after extending the constant field -/

section
variable {Ω : Type} [Field Ω] [Algebra B E] [Algebra B U] [Algebra E Ω] [Algebra U Ω]
    [Algebra B Ω] [IsScalarTower B U Ω] [IsScalarTower B E Ω]

theorem normal_compositum [Normal E Ω] [Normal B U] :
    Normal E (constantCompositum E U Ω) := by
  apply normal_iff_forall_map_le'.mpr
  intro σ
  rw [constantCompositum_def,adjoin_map,adjoin_le_iff]
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  apply subset_adjoin
  exact ⟨_,(σ.restrictScalars B).restrictNormal_commutes U x⟩

theorem exchange [Algebra C E] [Algebra C Ω] [IsScalarTower C E Ω]
    (he : constantCompositum B C E = ⊤) (hu : constantCompositum E U Ω = ⊤) :
    constantCompositum U C Ω = ⊤ := by
  let M := constantCompositum U C Ω
  have hl : (IsScalarTower.toAlgHom B E Ω).fieldRange ≤ M.restrictScalars B := by
    rw [compositum_image he]
    exact (constantCompositum_le_iff _ _ _).mpr fun _ => algebraMap_mem_constantCompositum _ _ _ _
  let N : IntermediateField E Ω :=
    { M.toSubfield with algebraMap_mem' := fun e => hl ⟨e,rfl⟩ }
  have hn : constantCompositum E U Ω ≤ N :=
    (constantCompositum_le_iff _ _ _).mpr fun u => M.algebraMap_mem u
  rw [hu] at hn
  exact eq_top_iff.mpr fun x _ => hn (mem_top (x:=x))

variable {L : Type} [Field L] [Algebra E L] [Algebra L Ω] [IsScalarTower E L Ω]

theorem capture_generator [FiniteDimensional E L] [Algebra.IsSeparable E L] :
    ∃ y : Ω, ∀ W : IntermediateField E Ω, y ∈ W →
      ∃ (_ : Algebra L W) (_ : IsScalarTower L W Ω), IsScalarTower E L W := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element E L
  let f := IsScalarTower.toAlgHom E L Ω
  refine ⟨f x,fun W hw => ?_⟩
  have hl : f.fieldRange ≤ W := by
    rw [AlgHom.fieldRange_eq_map,← hx,adjoin_map,Set.image_singleton]
    exact adjoin_simple_le_iff.mpr hw
  let a := f.codRestrict W.toSubalgebra (fun t => hl ⟨t,rfl⟩)
  let _ := a.toAlgebra
  exact ⟨inferInstance,IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm⟩

end

/-! ## A finite arithmetic extension large enough to contain a given geometric cover -/

section
open AWC.Curve
variable {L : Type} [Field L] [Algebra B E] [Algebra E L] [Algebra.IsAlgebraic B E]
    [FiniteDimensional E L] [CharZero B]
attribute [local instance 2000] Algebra.toSMul

theorem capture_cover (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L]
    {θ : B ≃+* B} (ht : IsOfFinOrder θ) :
    ∃ (U V : Type) (_ : Field U) (_ : Field V) (_ : Algebra B U) (_ : Algebra E V)
      (_ : Algebra B V) (_ : Algebra U V) (_ : Algebra L V)
      (_ : IsScalarTower B U V) (_ : IsScalarTower B E V) (_ : IsScalarTower E L V)
      (_ : FiniteDimensional B U) (_ : IsGalois B U) (_ : FiniteDimensional E V)
      (_ : IsGalois E V) (τ : U ≃+* U), Extends τ θ ∧ constantCompositum E U V = ⊤ := by
  let Ω := AlgebraicClosure L
  let _ := ((algebraMap L Ω).comp (algebraMap E L)).toAlgebra
  let _ : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := ((algebraMap E Ω).comp (algebraMap B E)).toAlgebra
  let _ : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure E Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans E L Ω⟩
  let _ := Algebra.IsAlgebraic.trans B E Ω
  let _ := Algebra.charZero_of_charZero B E
  obtain ⟨y,hy⟩ := capture_generator (E:=E) (L:=L) (Ω:=Ω)
  obtain ⟨U,_,_,_,_,_,_,τ,hτ,hu⟩ := capture ht y
  let V := constantCompositum E U Ω
  let _ := constantCompositumAlgebra E U Ω
  let _ := isScalarTower_constantCompositum E U Ω
  let _ := isScalarTower_base_constantCompositum B E U Ω
  have hv : constantCompositum E U V = ⊤ := (constantCompositum_eq_top_iff _ _ _ _).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k:=B) hv
  let _ := normal_compositum (B:=B) (U:=U) (E:=E) (Ω:=Ω)
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨_,_,_⟩ := hy V (algebraMap_mem_constantCompositum _ _ _ u)
  exact ⟨U,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨⟩,τ,hτ,hv⟩

end

/-! ## A stable geometric count suffices over a nonclosed constant field -/

variable {G : Type*} [Group G] {p m : ℕ} [Algebra C E]

/-- Every sufficiently large finite Galois extension gives the same count. -/
def StableCount (p : ℕ) (G : Type*) [Group G] (D : Finset (Place C E)) (m : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra E L) (_ : FiniteDimensional E L),
    ∀ (V : Type) [Field V] [Algebra E V] [Algebra C V] [IsScalarTower C E V]
      [FiniteDimensional E V] [IsGalois E V] [Algebra L V] [IsScalarTower E L V],
      Nat.card (Covers p D V G) = m

variable [Algebra K B] [Algebra K C] [Algebra K E] [Algebra B E]
    [IsScalarTower K B E] [IsScalarTower K C E]
    [IsAlgClosed C] [CharZero K] [Algebra.IsAlgebraic K C] [Algebra.IsIntegral B E]
    {T : Finset (Place K B)} {D : Finset (Place C E)} {θ : B ≃+* B}

theorem StableCount.realize (hm : StableCount p G D m)
    (h : IsFunctionField C E) (he : constantCompositum B C E = ⊤)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T) (ht : IsOfFinOrder θ) :
    CountRealized p G T θ m := by
  obtain ⟨L,_,_,_,hl⟩ := hm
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
  exact ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,τ,hτ,(Nat.card_congr (coverEquiv h he (exchange he hv) hd)).trans (hl V)⟩

end AWC.Arithmetic
