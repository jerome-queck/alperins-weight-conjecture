-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GeometricGroup

/-! # Symmetries of intermediate fields -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]

/-! ## Conjugation of geometric quotients by lifts of a cyclic symmetry -/

section
variable {P : (geometric K B U →* G) → Prop}

section
def Stable (θ : B ≃+* B) (β : K ≃+* K) (P : (geometric K B U →* G) → Prop) : Prop :=
  ∀ (i : ℕ) (η : U ≃+* U) (h : Extends η (θ^i)) (ht : Extends η (β^i))
    (φ : geometric K B U →* G), P φ → P (φ.comp (geomConj h ht).toMonoidHom)

namespace Stable
open LiftGroup
variable (s : Stable θ β P) (he : Extends θ β) (hf : IsOfFinOrder θ)

def pull (g : liftGroup θ U) (x : Subtype P) : Subtype P :=
  let h := (power g hf).choose_spec
  let ht := h.trans (he.pow _)
  ⟨_,s _ _ h ht x.val x.property⟩

theorem apply_pull (g : liftGroup θ U) (x : Subtype P) (z z' : geometric K B U)
    (h : ∀ t, z'.val t = top θ U g (z.val ((top θ U g).symm t))) :
    (s.pull he hf g x).val z = x.val z' :=
  congrArg x.val (geometric_ext (fun t => (h t).symm))

@[instance_reducible] def action : MulAction (liftGroup θ U) (Subtype P) where
  smul g x := s.pull he hf g⁻¹ x
  one_smul x := by
    apply Subtype.ext;apply MonoidHom.ext
    intro z
    exact s.apply_pull he hf 1 x z z (fun _ => rfl)
  mul_smul f g x := by
    apply Subtype.ext;apply MonoidHom.ext
    intro z
    change (s.pull he hf (f*g)⁻¹ x).val z =
      (s.pull he hf f⁻¹ (s.pull he hf g⁻¹ x)).val z
    rw [mul_inv_rev]
    apply congrArg x.val
    apply geometric_ext
    exact fun _ => rfl

theorem fixes {g : liftGroup θ U} {x : Subtype P}
    (hg : g ∈ @MulAction.stabilizer (liftGroup θ U) (Subtype P) _ (s.action he hf) x)
    (z z' : geometric K B U)
    (h : ∀ t, z'.val t = top θ U g (z.val ((top θ U g).symm t))) :
    x.val z' = x.val z := by
  let _ := s.action he hf
  have hx : s.pull he hf g⁻¹⁻¹ x = x :=
    MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer _ x).inv_mem hg)
  rw [inv_inv] at hx
  exact (s.apply_pull he hf g x z z' h).symm.trans (by rw [hx])

end Stable

end

/-! ## A small orbit gives a semilinear symmetry normalizing the descent group -/

open LiftGroup

theorem over_conj_incl (g : liftGroup θ U) {θ' : B ≃+* B} (h : Extends (top θ U g) θ')
    (f : Gal(U/B)) : incl θ U (overConj h f) = g * incl θ U f * g⁻¹ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact RingEquiv.ext fun _ => rfl
  change (1 : zpowers θ) = proj θ U g * 1 * (proj θ U g)⁻¹
  simp

structure Chosen (p : ℕ) (M : Subgroup Gal(U/B)) (φ : geometric K B U →* G)
    (h : Extends τ θ) (ht : Extends τ β) : Prop where
  p_group : IsPGroup p M
  stable : Invariant φ M
  normalizes : ∀ f : Gal(U/B), f ∈ M ↔ overConj h f ∈ M
  fixes : ∀ z, φ (geomConj h ht z) = φ z

variable [FiniteDimensional B U] [Fact p.Prime]

theorem Stable.select (s : Stable θ β P) (he : Extends θ β) (hf : IsOfFinOrder θ)
    (hτ : Extends τ θ) [Finite (Subtype P)] (hd : ¬ p^b ∣ Nat.card (Subtype P)) :
    ∃ (φ : geometric K B U →* G) (M : Subgroup Gal(U/B)) (j : ℕ) (η : U ≃+* U)
        (h : Extends η (θ^j)),
      P φ ∧ Chosen p M φ h (h.trans (he.pow _)) ∧ ¬ p^b ∣ j*M.index := by
  let _ := LiftGroup.finite (U:=U) hf
  let _ := s.action he hf
  obtain ⟨φ,H,hp,hH,hh⟩ := small_stabilizer (liftGroup θ U) hd
  obtain ⟨j,g,hg,ht,hj⟩ := LiftGroup.select hτ hf hh
  refine ⟨φ.val,H.comap (incl θ U),j,_,ht,φ.property,
    ⟨hp.comap_of_injective _ incl_inj,?_,?_,?_⟩,hj⟩
  · intro f hfm z
    exact s.fixes he hf (g:=incl θ U f) (x:=φ) (hH hfm) z (MulAut.conjNormal f z)
      (fun _ => rfl)
  · intro f
    rw [mem_comap,mem_comap,over_conj_incl]
    exact (mem_normalizer_iff.mp (H.le_normalizer hg)) _
  · intro z
    exact s.fixes he hf (x:=φ) (hH hg) z _ (fun _ => rfl)

end

/-! ## The constant field of a fixed subextension -/

section
open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]

def Constants (M : Subgroup Gal(U/B)) (K R : Type) [Field K] [Field R]
    [Algebra K U] [Algebra R U] : Prop :=
  ∀ x : U, x ∈ Set.range (algebraMap R U) ↔ IsAlgebraic K x ∧ ∀ g ∈ M, g x = x

theorem constants_exist (K : Type) [Field K] [Algebra K B] [Algebra K U]
    [IsScalarTower K B U] [FiniteDimensional K (algebraicClosure K U)]
    (M : Subgroup Gal(U/B)) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (_ : Algebra R U)
      (_ : IsScalarTower K R U), FiniteDimensional K R ∧ Constants M K R := by
  let R := algebraicClosure K U ⊓ (fixedField M).restrictScalars K
  have hl : R ≤ algebraicClosure K U := inf_le_left
  have hf : FiniteDimensional K R :=
    FiniteDimensional.of_injective (inclusion hl).toLinearMap (inclusion hl).injective
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,hf,fun x => ?_⟩
  have hh : x ∈ Set.range (algebraMap R U) ↔ x ∈ R :=
    ⟨by rintro ⟨z,rfl⟩;exact z.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  rw [hh,show x ∈ R ↔ x ∈ algebraicClosure K U ∧ x ∈ fixedField M from Iff.rfl,
    mem_algebraicClosure_iff,mem_fixedField_iff]

def onConstants (K : Type) [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    (g : Gal(U/B)) : Gal((algebraicClosure K U)/K) where
  toFun x := ⟨g x.val,mem_algebraicClosure_iff.mpr
    (algebraic_motion (τ:=g.toRingEquiv) (β:=RingEquiv.refl K)
      (g.restrictScalars K).commutes (mem_algebraicClosure_iff.mp x.property))⟩
  invFun x := ⟨g.symm x.val,mem_algebraicClosure_iff.mpr
    (algebraic_motion (τ:=g.symm.toRingEquiv) (β:=RingEquiv.refl K)
      (g.symm.restrictScalars K).commutes (mem_algebraicClosure_iff.mp x.property))⟩
  left_inv _ := Subtype.ext (g.symm_apply_apply _)
  right_inv _ := Subtype.ext (g.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_smul' c x := Subtype.ext (map_smul (g.restrictScalars K) c x.val)

def resHom (K B U : Type) [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] :
    Gal(U/B) →* Gal((algebraicClosure K U)/K) :=
  ⟨⟨onConstants K,rfl⟩,fun _ _ => rfl⟩

theorem res_ker : (resHom K B U).ker = geometric K B U := by
  ext g
  rw [MonoidHom.mem_ker,geom_iff]
  refine ⟨fun h x hx => ?_,fun h => AlgEquiv.ext fun x => Subtype.ext
    (h x.val (mem_algebraicClosure_iff.mp x.property))⟩
  exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x,mem_algebraicClosure_iff.mpr hx⟩ :
    algebraicClosure K U))

omit [Algebra K R] [IsScalarTower K R U] in
theorem Constants.fixed_iff [FiniteDimensional K (algebraicClosure K U)] (a : Constants M K R)
    (g : Gal(U/B)) :
    (∀ r : R, g (algebraMap R U r) = algebraMap R U r) ↔ g ∈ geometric K B U ⊔ M := by
  constructor
  · intro h
    have he : resHom K B U g ∈ M.map (resHom K B U) := by
      rw [← fixingSubgroup_fixedField (M.map _),IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hm : x.val ∈ Set.range (algebraMap R U) := by
        refine (a _).mpr ⟨mem_algebraicClosure_iff.mp x.property,fun f hf => ?_⟩
        exact congrArg Subtype.val ((mem_fixedField_iff _ _).mp hx (resHom K B U f) ⟨f,hf,rfl⟩)
      obtain ⟨r,hr⟩ := hm
      exact Subtype.ext (show g x.val = x.val by rw [← hr,h])
    obtain ⟨m,hm,hg⟩ := he
    have hn : g*m⁻¹ ∈ geometric K B U := by
      rw [← res_ker,MonoidHom.mem_ker,map_mul,map_inv,hg,mul_inv_cancel]
    exact mem_sup_of_normal_left.mpr ⟨_,hn,m,hm,inv_mul_cancel_right _ _⟩
  intro h r
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_left.mp h
  have hr := (a (algebraMap R U r)).mp ⟨r,rfl⟩
  rw [AlgEquiv.mul_apply,hr.2 _ hy,geom_iff.mp hx _ hr.1]

end

/-! ## Restricting a semilinear symmetry to fixed fields and constants -/

open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]

def Preserves (h : Extends τ θ) (M : Subgroup Gal(U/B)) :=
  ∀ f, f ∈ M ↔ overConj h f ∈ M

theorem Preserves.fixed {h : Extends τ θ} (hm : Preserves h M) (x : U) :
    (∀ g ∈ M, g x = x) ↔ ∀ g ∈ M, g (τ x) = τ x := by
  constructor
  · intro hx g hg
    have he := hx (overConj h.symm g) ((hm _).mpr (by rwa [overConj_symm']))
    rw [overConj_apply,RingEquiv.symm_symm] at he
    exact (τ.symm_apply_eq.mp he)
  intro hx g hg
  have he := hx _ ((hm _).mp hg)
  rw [overConj_apply,τ.symm_apply_apply] at he
  exact τ.injective he

theorem Preserves.motion {h : Extends τ θ} (hm : Preserves h M) :
    ∃ ρ : fixedField M ≃+* fixedField M, Extends τ ρ := by
  apply restrict_motion
  intro x
  have he (z : U) : z ∈ Set.range (algebraMap (fixedField M) U) ↔ ∀ g ∈ M, g z = z :=
    (show z ∈ Set.range (algebraMap (fixedField M) U) ↔ z ∈ fixedField M from
      ⟨by rintro ⟨c,rfl⟩;exact c.property,fun hz => ⟨⟨_,hz⟩,rfl⟩⟩).trans (mem_fixedField_iff _ _)
  rw [he,he,hm.fixed]

theorem lower_motion {ρ : R ≃+* R} (ht : Extends τ β) (hr : Extends τ ρ) :
    Extends ρ β := by
  intro c
  apply (algebraMap R U).injective
  rw [← hr,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,ht]

omit [Algebra K B] [IsScalarTower K B U] in
theorem Constants.motion (a : Constants M K R) {h : Extends τ θ}
    (hm : Preserves h M) (ht : Extends τ β) :
    ∃ ρ : R ≃+* R, Extends τ ρ ∧ Extends ρ β := by
  have he (x : U) : x ∈ Set.range (algebraMap R U) ↔ τ x ∈ Set.range (algebraMap R U) := by
    rw [a,a,hm.fixed]
    refine and_congr ⟨algebraic_motion ht,fun hx => ?_⟩ Iff.rfl
    simpa using algebraic_motion ht.symm hx
  obtain ⟨ρ,hr⟩ := restrict_motion R τ he
  exact ⟨ρ,hr,lower_motion ht hr⟩

/-! ## The quotient over the descended constants and its symmetry -/

variable {E : Type} [Field E] [Algebra B E] [Algebra E U] [IsScalarTower B E U]
    [Algebra R E] [IsScalarTower R E U]
    {φ : geometric K B U →* G} {ψ : Gal(U/E) →* G}

abbrev forget (B E U : Type) [Field B] [Field E] [Field U]
    [Algebra B E] [Algebra E U] [Algebra B U] [IsScalarTower B E U] :
    Gal(U/E) →* Gal(U/B) := AlgEquiv.restrictScalarsHom B

theorem forget_inj : Injective (forget B E U) :=
  fun _ _ h => AlgEquiv.ext fun z => DFunLike.congr_fun h z

theorem forget_range {f : Gal(U/B)} :
    f ∈ (forget B E U).range ↔ ∀ x : E, f (algebraMap E U x) = algebraMap E U x := by
  constructor
  · rintro ⟨g,rfl⟩
    exact g.commutes
  intro h
  exact ⟨AlgEquiv.ofCommutes f.toRingEquiv h,rfl⟩

def Generated (B R E U : Type) [Field B] [Field R] [Field E] [Field U]
    [Algebra B U] [Algebra R U] [Algebra E U] : Prop :=
  ∀ f : Gal(U/B), (∀ r : R, f (algebraMap R U r) = algebraMap R U r) →
    ∀ e : E, f (algebraMap E U e) = algebraMap E U e

omit [Algebra K R] [IsScalarTower K R U] in
theorem Constants.full [FiniteDimensional K (algebraicClosure K U)] (a : Constants M K R)
    (h : Generated B R E U) : (forget B E U).range = geometric K B U ⊔ M := by
  ext g
  rw [forget_range,← a.fixed_iff]
  exact ⟨fun he r => by rw [IsScalarTower.algebraMap_apply R E U,he],h g⟩

theorem index_forget [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E U]
    [IsGalois E U] [FiniteDimensional B E] : (forget B E U).range.index = finrank B E := by
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R:=E) (M:=U))
  rw [finrank_mul_finrank,← IsGalois.card_aut_eq_finrank E U,
    ← IsGalois.card_aut_eq_finrank B U,Nat.card_congr
      (MonoidHom.ofInjective (forget_inj (B:=B) (E:=E) (U:=U))).toEquiv]
  exact index_mul_card _

theorem Enlarges.preserves
    (d : Enlarges (forget B E U) M φ ψ) {h : Extends τ θ} {ht : Extends τ β}
    (hc : Chosen p M φ h ht) {ρ : E ≃+* E} (hr : Extends τ ρ) :
    Preserves hr ψ.ker := by
  intro f
  obtain ⟨x,m,hx⟩ := decompose d.full f
  have he : forget B E U (overConj hr f) =
      (geomConj h ht x).val * overConj h m.val := by
    change overConj h (forget B E U f) = _
    rw [hx,geomConj_val]
    apply AlgEquiv.ext
    intro z
    rw [AlgEquiv.mul_apply,overConj_apply,overConj_apply,overConj_apply,
      AlgEquiv.mul_apply,τ.symm_apply_apply]
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,d.agrees f x m hx,
    d.agrees _ _ ⟨_,(hc.normalizes _).mp m.property⟩ he,hc.fixes]

end AWC.Arithmetic
