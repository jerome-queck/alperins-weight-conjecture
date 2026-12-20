-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SphereSystems
public import AWC.RealizeByCard

/-! # Constructing a saturated Galois cover -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic

/-! ## Delete auxiliary unramified points from a generating system -/

section
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V]
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)} {S : Finset (Place C F)}

def UnramifiedAway (S : Finset (Place C F)) (V : Type) [Field V] [Algebra F V]
    [Algebra C V] [IsScalarTower C F V] [FiniteDimensional F V] :=
  ∀ P : Place C V, P.restrict C F ∉ S → inertia F P = ⊥

theorem filter_prod {J : Type*} [Group J] (f : Fin r → J) (p : Fin r → Bool)
    (hp : ∀ i, p i ≠ true → f i = 1) (l : List (Fin r)) :
    ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : p i = true
    · simp [hi,ih]
    simp [hi,hp i hi,ih]

theorem SphereData.trim (h : SphereData S v a) (hu : UnramifiedAway S V) :
    ∃ (n : ℕ) (w : Fin n → Place C V) (b : Fin n → Gal(V/F)),
      SphereData S w b ∧ points F w = S := by
  classical
  let p (i : Fin r) := decide ((v i).restrict C F ∈ S)
  have hp (i : Fin r) (hi : p i ≠ true) : a i = 1 := by
    have hn : (v i).restrict C F ∉ S := fun hm => hi (decide_eq_true hm)
    have hm := mem_zpowers (a i)
    rw [← h.cyclic i,hu _ hn,Subgroup.mem_bot] at hm
    exact hm
  let l := (List.finRange r).filter p
  have hl (i : Fin r) : (∃ j, l.get j = i) ↔ (v i).restrict C F ∈ S := by
    rw [← List.mem_iff_get]
    simp [l,p]
  have hw : points F (v ∘ l.get) = S := by
    ext P
    rw [points,mem_labels]
    constructor
    · rintro ⟨i,rfl⟩
      exact (hl _).mp ⟨i,rfl⟩
    intro hm
    obtain ⟨i,rfl⟩ := mem_labels.mp (h.contains hm)
    obtain ⟨j,rfl⟩ := (hl i).mpr hm
    exact ⟨j,rfl⟩
  refine ⟨_,v ∘ l.get,a ∘ l.get,⟨⟨?_,?_⟩,?_,hw.ge,fun i => h.cyclic _,?_⟩,hw⟩
  · rw [← List.map_ofFn,List.ofFn_get,filter_prod a p hp,← List.ofFn_eq_map]
    exact h.prod
  · apply top_unique
    rw [← h.gen,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : p i = true
    · obtain ⟨j,rfl⟩ := (hl i).mpr (of_decide_eq_true hi)
      exact Subgroup.subset_closure ⟨j,rfl⟩
    rw [hp i hi]
    exact one_mem _
  · exact h.distinct.comp (fun _ _ e => ((List.nodup_finRange r).filter p).get_inj_iff.mp e)
  rw [hw]
  exact hu

end

/-! ## The compositum of two finite Galois covers -/

open Function Module IntermediateField TauCeti Subgroup AWC.Sheets

section
theorem joint_normal (F E M L : Type) [Field F] [Field E] [Field M] [Field L]
    [Algebra F E] [Algebra F M] [Algebra E L] [Algebra M L] [Algebra F L]
    [IsScalarTower F E L] [IsScalarTower F M L] [Normal F E] [Normal F M] [Normal F L] :
    Normal F (constantCompositum E M L) := by
  let N := constantCompositum E M L
  change Normal F (N.restrictScalars F)
  refine normal_iff_forall_map_le'.mpr ?_
  rintro σ _ ⟨x,hx,rfl⟩
  change σ x ∈ N
  change x ∈ constantCompositum E M L at hx
  rw [constantCompositum_def] at hx
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨c,rfl⟩ := hx
    rw [← σ.restrictNormal_commutes M]
    exact algebraMap_mem_constantCompositum _ _ _ _
  | algebraMap x =>
    rw [← σ.restrictNormal_commutes E]
    exact N.algebraMap_mem _
  | add _ _ _ _ h1 h2 => rw [map_add];exact N.add_mem h1 h2
  | inv _ _ h1 => rw [map_inv₀];exact N.inv_mem h1
  | mul _ _ _ _ h1 h2 => rw [map_mul];exact N.mul_mem h1 h2

attribute [local instance 2000] Algebra.toSMul

theorem joint_exists (F E M : Type) [Field F] [Field E] [Field M] [CharZero F]
    [Algebra F E] [Algebra F M] [FiniteDimensional F E] [FiniteDimensional F M]
    [IsGalois F E] [IsGalois F M] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra E L) (_ : Algebra M L)
      (_ : IsScalarTower F E L) (_ : IsScalarTower F M L)
      (_ : FiniteDimensional F L) (_ : IsGalois F L), constantCompositum E M L = ⊤ := by
  let Ω := AlgebraicClosure E
  let _ := ((algebraMap E Ω).comp (algebraMap F E)).toAlgebra
  let _ : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans F E Ω⟩
  let f : M →ₐ[F] Ω := IsAlgClosed.lift
  let _ := f.toAlgebra
  let _ : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let L := constantCompositum E M Ω
  let _ := constantCompositumAlgebra E M Ω
  let _ := isScalarTower_constantCompositum E M Ω
  let _ := isScalarTower_base_constantCompositum F E M Ω
  have hl : constantCompositum E M L = ⊤ := (constantCompositum_eq_top_iff _ _ _ _).mpr rfl
  let _ := finiteDimensional_of_constantCompositum_eq_top (k:=F) hl
  let _ := FiniteDimensional.trans F E L
  let _ := joint_normal F E M Ω
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,⟨⟩,hl⟩

end

/-! ## Enlarging an unramified cover without losing homomorphisms -/

section
variable {C F E M L : Type} [Field C] [Field F] [Field E] [Field M] [Field L]
    [Algebra F E] [Algebra F M] [FiniteDimensional F E] [FiniteDimensional F M]
    [IsGalois F E] [IsGalois F M]
variable [Algebra C F] [Algebra C E] [Algebra C L]
    [Algebra F L] [Algebra E L] [IsScalarTower C F E] [IsScalarTower C F L]
    [IsScalarTower C E L] [IsScalarTower F E L] [FiniteDimensional F L]
    [FiniteDimensional E L] {S : Finset (Place C F)}

theorem UnramifiedAway.fixed (he : UnramifiedAway S E) {P : Place C L}
    (hp : P.restrict C F ∉ S) {g : Gal(L/F)} (hg : g ∈ inertia F P) (x : E) :
    g (algebraMap E L x) = algebraMap E L x := by
  have hh := inertia_down (f:=g.restrictNormal E) (K:=C) (g.restrictNormal_commutes E) hg
  rw [he _ (by rwa [Place.restrict_restrict]),Subgroup.mem_bot] at hh
  rw [← g.restrictNormal_commutes E,hh]
  rfl

variable [Algebra C M] [Algebra M L] [IsScalarTower C F M] [IsScalarTower F M L]
    [IsScalarTower C M L] [FiniteDimensional M L]

theorem UnramifiedAway.joint (he : UnramifiedAway S E) (hm : UnramifiedAway S M)
    (hl : constantCompositum E M L = ⊤) : UnramifiedAway S L := by
  intro P hp
  refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
  have hh : g.toRingEquiv.toRingHom = RingHom.id L :=
    compositum_ext hl (he.fixed hp hg) (hm.fixed hp hg)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x

omit [Algebra C F] [Algebra C E] [Algebra C L] [Algebra C M] [IsScalarTower C F E]
    [IsScalarTower C E L] [IsScalarTower C F L] [IsScalarTower C M L]
    [IsScalarTower C F M] [FiniteDimensional M L] [FiniteDimensional F M] in
theorem hom_increase (L : Type) [Field L] [Algebra F L] [Algebra M L] [IsScalarTower F M L]
    [FiniteDimensional F L] [IsGalois F L] (G : Type*) [Group G] [Finite G] :
    Nat.card (Gal(M/F) →* G) ≤ Nat.card (Gal(L/F) →* G) := by
  let _ := finite_homs Gal(L/F) G
  refine Nat.card_le_card_of_injective (fun ψ : Gal(M/F) →* G => ψ.comp (res F M L)) ?_
  intro ψ φ h
  apply MonoidHom.ext
  intro g
  obtain ⟨f,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
  exact DFunLike.congr_fun h f

end

/-! ## A lower bound for covers of the sphere gives a saturated cover -/

variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {D : Finset (Place C E)}

/-- The existence part needed over a punctured sphere, stated purely as a lower bound. -/
def LargeCovers (C F : Type) [Field C] [Field F] [Algebra C F] (W : Type*) [Group W] : Prop :=
  ∀ S₀ : Finset (Place C F), ∃ (S : Finset (Place C F))
    (M : Type) (_ : Field M) (_ : Algebra F M) (_ : Algebra C M)
    (_ : IsScalarTower C F M) (_ : FiniteDimensional F M) (_ : IsGalois F M),
    S₀ ⊆ S ∧ UnramifiedAway S M ∧ Nat.card W ^ (S.card - 1) ≤ Nat.card (Gal(M/F) →* W)

attribute [local instance 2000] Algebra.toSMul

omit [IsAlgClosed C] in
theorem Systems.saturate (h : Systems C F) (hl : LargeCovers C F G)
    (D : Finset (Place C E)) : Saturated F D G := by
  obtain ⟨_,v,_,hv⟩ := h E (project F D)
  obtain ⟨S,M,_,_,_,_,_,_,hs,hm,hg⟩ := hl (points F v)
  have he : UnramifiedAway S E := fun P hp => hv.away P (fun he => hp (hs he))
  let _ := Algebra.charZero_of_charZero C F
  obtain ⟨L,_,_,_,_,_,_,_,_,hj⟩ := joint_exists F E M
  let _ := ((algebraMap F L).comp (algebraMap C F)).toAlgebra
  let _ : IsScalarTower C F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₃₄ C F E L
  let _ := IsScalarTower.to₁₃₄ C F M L
  let _ := FiniteDimensional.right F E L
  let _ := FiniteDimensional.right F M L
  let _ := IsGalois.tower_top_of_isGalois F E L
  obtain ⟨_,_,_,ha⟩ := h L S
  obtain ⟨r,w,b,hb,hw⟩ := ha.trim (he.joint hm hj)
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,r,w,b,?_,?_⟩
  · exact { hb with contains := fun _ hx => hb.contains (hs (hv.contains hx)) }
  rw [← hw,hb.size] at hg
  exact hb.toLoops.realizes (hg.trans (hom_increase L G))

theorem Systems.stable (h : Systems C F) (d : DoubleCover C F E)
    (hl : LargeCovers C F (Double G)) :
    StableCount p G D (generatingCount p D.card G) := by
  let _ := Fintype.ofFinite G
  exact Saturated.stable h d (h.saturate hl D)

end AWC.Arithmetic
