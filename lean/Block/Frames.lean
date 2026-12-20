-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Response

/-! # Matching local tests across extensions -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

/-! ## Compatibility of the local test with extension of constants -/

section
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
    {he : constantCompositum B C E = ⊤} {hv : constantCompositum U C V = ⊤}

variable [Algebra.IsIntegral U V]

omit [IsScalarTower K B U] in
theorem response_pull (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hg : g ∈ inertia E W) (hm : m ≠ 0) :
    Response (W.restrict K U) (geometricEquiv (K:=K) he hv g).val m z c ↔
      Response W g m (algebraMap K C z) c := by
  let _ := isSeparable_of_constantCompositum_eq_top (k:=K) he
  have hu := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) hv W
  have heq : Place.ramificationIdx E W = Place.ramificationIdx B (W.restrict K U) := by
    have e := Place.ramificationIdx_restrict_mul (F₀:=B) (F₁:=U) (k₁:=K) W
    rw [hu,one_mul,Place.ramificationIdx_restrict_mul (F₁:=E) (k₁:=C),
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k:=K) he,mul_one] at e
    exact e
  have ho (y : U) : W.ord (algebraMap U V y) = (W.restrict K U).ord y := by
    rw [Place.ord_algebraMap_restrict K U,hu,Nat.cast_one,one_mul]
  have hh (y : U) :
      (W.restrict K U).valuation ((geometricEquiv (K:=K) he hv g).val y / y -
        algebraMap K U z) < 1 ↔
      W.valuation (g (algebraMap U V y) / algebraMap U V y - algebraMap C V (algebraMap K C z)) < 1 := by
    rw [← ((Place.restrict_eq_iff_isEquiv_comap K U W _).mp rfl).lt_one_iff_lt_one,
      Valuation.comap_apply,map_sub,map_div₀,
      show algebraMap U V ((geometricEquiv (K:=K) he hv g).val y) = _ from
        pull_apply (K:=K) (C:=C) (B:=B) g y,
      ← IsScalarTower.algebraMap_apply K U V,← IsScalarTower.algebraMap_apply K C V]
  constructor
  · rintro ⟨y,hy,h,r⟩
    exact ⟨algebraMap U V y,(map_ne_zero _).mpr hy,by rw [ho,heq,h],(hh y).mp r⟩
  intro hr
  obtain ⟨x,_,hx,_⟩ := id hr
  obtain ⟨y,hy,hy'⟩ := ord_nonzero (W.restrict K U) (W.ord x)
  refine ⟨y,hy,by rw [hy',hx,heq],(hh y).mpr ?_⟩
  exact hr.test hg hm ((map_ne_zero _).mpr hy) (by rw [ho,hy',hx])

end

/-! ## Semilinear symmetry transports the local choice -/

section
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]

def Based (m : ℕ) (z : K) (c : ℤ) (P : Place K B) (g : geometric K B U) : Prop :=
  ∃ W : Place K U, W.restrict K B = P ∧ g ∈ localGroup B W ∧ Response W g.val m z c

def Frame (m : ℕ) (z : K) (c : ℤ) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) : Prop :=
  ∀ P ∈ T, Based m z c P (u P)

variable [CharZero K] [IsGalois B U]

theorem local_card (W : Place K U) :
    Nat.card (localGroup B W) = Place.ramificationIdx B W :=
  (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_geometric _)).toEquiv).trans
    (inertia_card _)

theorem Based.move (hu : Based m z c P g) (h : Extends τ θ) (hs : Extends θ β) (hz : β z = z) :
    Based m z c (Place.equivOfRingEquiv β θ hs P) (geomConj h (h.trans hs) g) := by
  obtain ⟨W,rfl,hg,x,hx,ho,hv⟩ := hu
  let W' := Place.equivOfRingEquiv β τ (h.trans hs) W
  have e := local_conj h (h.trans hs) W
  have hc : Place.ramificationIdx B W' = Place.ramificationIdx B W := by
    rw [← local_card,← local_card,← e,Subgroup.card_map_of_injective
      (show Injective (geomConj h (h.trans hs)).toMonoidHom from (geomConj h (h.trans hs)).injective)]
  refine ⟨W',restrict_move (h.trans hs) h hs W,?_,τ x,(map_ne_zero _).mpr hx,?_,?_⟩
  · rw [← e]
    exact ⟨_,hg,rfl⟩
  · rw [hc,Place.ord_equivOfRingEquiv,τ.symm_apply_apply,ho]
  have ht : τ.symm (algebraMap K U z) = algebraMap K U z := by
    rw [(h.trans hs).symm _,β.symm_apply_eq.mpr hz.symm]
  rw [Place.valuation_equivOfRingEquiv,map_sub,map_div₀,ht,geomConj_val,overConj_apply,
    τ.symm_apply_apply,τ.symm_apply_apply]
  exact hv

end

/-! ## Choosing compatible local elements at all arithmetic marks -/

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

def MarkedLoops (m : ℕ) (z : C) (c : ℤ) (D : Finset (Place C E)) (L : Type)
    [Field L] [Algebra C L] [Algebra E L] [IsScalarTower C E L] [FiniteDimensional E L] :=
  ∀ W : Place C L, W.restrict C E ∈ D →
    ∃ x : Gal(L/E), inertia E W = zpowers x ∧ Tuned W x m z c

omit [IsAlgClosed C] [FiniteDimensional B U] [FiniteDimensional E V] [CharZero K]
    [Algebra.IsAlgebraic K C] in
theorem double_restrict (W : Place C V) :
    (W.restrict K U).restrict K B = (W.restrict C E).restrict K B := by
  let _ := IsScalarTower.to₁₂₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K C E V
  let _ : Algebra.IsIntegral B V := Algebra.IsIntegral.trans E
  rw [Place.restrict_restrict,Place.restrict_restrict]

theorem frame_exists (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hd : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (ht : MarkedLoops m (algebraMap K C z) c D L) :
    ∃ u : Place K B → geometric K B U, Frame m z c T u := by
  let _ := Algebra.charZero_of_charZero K C
  have h (P : Place K B) (hp : P ∈ T) : ∃ g : geometric K B U, Based m z c P g := by
    obtain ⟨Q,hQ,hp⟩ := hd.surjOn hp
    obtain ⟨W,rfl⟩ := Place.restrict_surjective (k:=C) (F:=E)
      (show IsFunctionField C V from hf.finite_extension) Q
    have hw : (W.restrict C L).restrict C E ∈ D := by
      rw [Place.restrict_restrict];exact hQ
    obtain ⟨x,hi,hx⟩ := ht _ hw
    have hh : x ∈ (inertia E W).map (res E L V) := by
      rw [res_inertia,hi]
      exact mem_zpowers _
    obtain ⟨g,hg,hg'⟩ := hh
    rw [← hg'] at hx
    refine ⟨geometricEquiv (K:=K) he hv g,W.restrict K U,?_,?_,?_⟩
    · exact (double_restrict W).trans hp
    · rw [← pull_inertia he hv]
      exact ⟨g,hg,rfl⟩
    exact (response_pull he hv hg hm).mpr hx.up.response
  choose! u hu using h
  exact ⟨u,hu⟩

end

/-! ## Reading a class function from any compatible lift -/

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

theorem read_at (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hz : orderOf (algebraMap K C z) = m) (hn : Nat.card G ∣ m)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w) (hφ : ∀ g : Gal(V/E), φ (geometricEquiv (K:=K) he hv g) = ψ (res E L V g))
    {Y : Place C L} (hY : Y.restrict C E ∈ D) {x : Gal(L/E)}
    (hi : inertia E Y = zpowers x) (hx : Tuned Y x m (algebraMap K C z) c)
    {f : geometric K B U} (hb : Based m z c ((Y.restrict C E).restrict K B) f) :
    w.coeff (φ f) = w.coeff (ψ x) := by
  let _ := Algebra.charZero_of_charZero K C
  obtain ⟨P,hP,hf',hr⟩ := hb
  obtain ⟨W,rfl⟩ := Place.restrict_surjective (k:=K) (F:=U)
    (show IsFunctionField C V from hf.finite_extension) P
  rw [double_restrict (E:=E)] at hP
  have hW : W.restrict C E ∈ D := (hd _).mpr (hP.symm ▸ (hd _).mp hY)
  have hh : Y.restrict C E = (W.restrict C L).restrict C E := by
    rw [Place.restrict_restrict]
    exact hj.injOn hY hW hP.symm
  obtain ⟨a,ha⟩ := Place.exists_smul_eq_of_restrict_eq hh
  have hY' : inertia E (W.restrict C L) = zpowers (a*x*a⁻¹) := by
    rw [← ha,inertia_smul (show IsFunctionField C L from hf.finite_extension),hi,mapped_zpowers]
    rfl
  have hx' := hx.move a
  rw [ha] at hx'
  rw [← pull_inertia he hv] at hf'
  obtain ⟨b,hb,rfl⟩ := hf'
  have hr' := (response_pull he hv hb hm).mp hr
  change w.coeff (φ (geometricEquiv (K:=K) he hv b)) = _
  rw [hφ,identify hb hY' hx' hr' hz (Nat.pos_of_ne_zero hm) hn ψ,
    map_mul ψ,map_mul ψ,map_inv ψ]
  exact (hw.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨ψ a,rfl⟩))).symm

end

/-! ## Invariance of the product over all marked points -/

variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable {R : Type u} [CommRing R] {w : MonoidAlgebra R G}
    {u : Place K B → geometric K B U} {φ : geometric K B U →* G}

def product (w : MonoidAlgebra R G) (T : Finset (Place K B))
    (u : Place K B → geometric K B U) (φ : geometric K B U →* G) : R :=
  ∏ P ∈ T, w.coeff (φ (u P))

def Consistent (m : ℕ) (z : K) (c : ℤ) (T : Finset (Place K B))
    (w : MonoidAlgebra R G) (φ : geometric K B U →* G) :=
  ∀ P ∈ T, ∀ f g, Based m z c P f → Based m z c P g → w.coeff (φ f) = w.coeff (φ g)

def InvariantValue (p : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B))
    (v : (geometric K B U →* G) → R) : Prop :=
  ∀ y : R, Stable θ β (fun φ => Onto p T φ ∧ v φ = y)

variable [CharZero K] [IsGalois B U]

theorem invariant_product (hu : Frame m z c T u) (hs : Extends θ β)
    (ht : ∀ i : ℕ, ∀ P : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ T ↔ P ∈ T)
    (hz : ∀ i : ℕ, (β^i) z = z)
    (hc : ∀ φ : geometric K B U →* G, Permitted p T φ → Consistent m z c T w φ) :
    InvariantValue p θ β T (product w T u) := by
  rintro y i η h h' φ ⟨⟨ho,ha⟩,rfl⟩
  refine ⟨⟨ho.comp (geomConj h h').surjective,permits_move (hs.pow i) (ht i) h ha⟩,?_⟩
  let e := Place.equivOfRingEquiv _ _ (hs.pow i)
  apply Finset.prod_bij (fun P _ => e P)
  · exact fun P hp => (ht i P).mpr hp
  · exact fun _ _ _ _ he => e.injective he
  · intro P hp
    exact ⟨e.symm P,(ht i _).mp (by change e (e.symm P) ∈ T; rwa [e.apply_symm_apply]),
      e.apply_symm_apply P⟩
  intro P hp
  have he : e P ∈ T := (ht i _).mpr hp
  exact hc φ ha _ he _ _ ((hu P hp).move h (hs.pow i) (hz i)) (hu _ he)

end AWC.Block.Marked
