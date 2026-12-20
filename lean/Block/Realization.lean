-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Formula
public import AWC.SphereExistence
public import AWC.FillingReduction

/-! # Simultaneous counts on an elliptic cover -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

/-! ## One compatible family of counts on a finite arithmetic cover -/

section
open AWC.Sheets

section
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]
variable {m : ℕ} {z : K} {c : ℤ} {W : Place C V} {g : Gal(V/E)}
variable [Algebra.IsIntegral B E] [Algebra.IsIntegral U V]
    {T : Finset (Place K B)} {D : Finset (Place C E)}
    {L : Type} [Field L] [Algebra C L] [Algebra E L] [Algebra L V]
    [IsScalarTower C E L] [IsScalarTower C L V] [IsScalarTower E L V]
    [FiniteDimensional E L] [IsGalois E L] [FiniteDimensional L V] [IsGalois L V]
    {G R : Type u} [Group G] [CommRing R] {w : MonoidAlgebra R G}
    {φ : geometric K B U →* G} {ψ : Gal(L/E) →* G}

variable {F : Type} [Field F] [Algebra C F] [Algebra F E] [Algebra F L]
    [IsScalarTower C F E] [IsScalarTower C F L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional F L] [IsGalois F E] [IsGalois F L]
    [Finite G] [IsDomain R] [CharZero R]
    {p r : ℕ} {u : Place K B → geometric K B U}
    {v : Fin r → Place C L} {a : Fin r → Gal(L/F)}

variable {θ : B ≃+* B} {β : K ≃+* K}

set_option maxHeartbeats 900000 in
theorem all_subgroups (he : constantCompositum B C E = ⊤)
    (hv : constantCompositum U C V = ⊤)
    (hz : orderOf (algebraMap K C z) = Nat.card G)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w) (hp : Supported p w)
    (h : Systems C F) (d : DoubleCover C F E)
    (ha : SphereData (Arithmetic.project F D) v a)
    (hg : Realizes a (Double G)) {ζ : C} (he' : algebraMap K C z = ζ^2)
    (ht : ∀ i, Tuned (v i) (a i) (2*Nat.card G) ζ c)
    (hs : Extends θ β)
    (ht' : ∀ i : ℕ, ∀ P : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ T ↔ P ∈ T)
    (hfix : ∀ i : ℕ, (β^i) z = z) :
    ∃ u : Place K B → geometric K B U, Models p D.card θ β T w u := by
  let _ := Algebra.charZero_of_charZero K C
  have hm : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hl : MarkedLoops (Nat.card G) (algebraMap K C z) c D L := by
    obtain ⟨χ,t,s⟩ := two_exists (V:=L) d.two
    rw [he']
    exact fun _ => tuned_over s d.top.finite_extension ha ht
  obtain ⟨u,hu⟩ := frame_exists d.top he hv hm hj hl
  have hh := fun H : Subgroup G => arithmetic_formula d.top he hv hm hz
    H.card_subgroup_dvd_card hd hj (cut_central H hw) (support_cut hp H) hu h d ha
    (hg.subgroup ha.toLoops H) he' ht
  exact ⟨u,fun H => (hh H).1,fun H => invariant_product hu hs ht' hfix (hh H).2⟩

end

/-! ## A common cyclic test for both sheets -/

section
variable {K C : Type} [Field K] [Field C] [Algebra K C] [IsAlgClosed C] {z : K} {m : ℕ}

theorem lift_root (hm : m ≠ 0) (hz : orderOf z = m) :
    ∃ ζ : rootsOfUnity (2*m) C, algebraMap K C z = (ζ.val : C)^2 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K C z) (by decide : 0 < 2)
  have h : x^(2*m) = 1 := by
    rw [pow_mul,hx,← map_pow,← hz,pow_orderOf_eq_one,map_one]
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by decide) hm)] at h
    exact zero_ne_one h
  let y := Units.mk0 x hn
  exact ⟨⟨y,(mem_rootsOfUnity _ _).mpr (Units.ext h)⟩,hx.symm⟩

theorem two_labels {r : ℕ} {d : Fin r → Profile} (h : ∑ i, (d i).turns = 4) :
    ∃ i j : Fin r, i ≠ j := by
  have hh := Finset.sum_le_card_nsmul Finset.univ (fun i => (d i).turns) 1
    (fun i _ => by unfold Profile.turns flag;split <;> simp)
  rw [h,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩

theorem separate {J W Z : Type*} [Group J] [Group W] [Group Z]
    {r : ℕ} {g : Fin r → J} (hg : Loops g) (hr : Realizes g (W × Z)) :
    Realizes g W ∧ Realizes g Z :=
  ⟨hr.smaller hg (MonoidHom.inl W Z) (fun _ _ he => congrArg Prod.fst he),
   hr.smaller hg (MonoidHom.inr W Z) (fun _ _ he => congrArg Prod.snd he)⟩

end

/-! ## Realizing all weighted counts on one finite cover -/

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

end

/-! ## Comparison on an elliptic curve over a characteristic-zero field -/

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
