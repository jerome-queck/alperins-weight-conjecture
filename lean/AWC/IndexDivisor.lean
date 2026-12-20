-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Inertia
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv
public import AWC.OrbitDivides
public import AWC.RRLocal
public import Mathlib.FieldTheory.SeparableDegree

/-! # Invariant divisors and translation periods -/

@[expose] public section
noncomputable section
namespace AWC.Curve

/-! ## Nonzero invariant vectors for faithful semilinear actions -/

section
section
open Finset
variable {G F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem automorphism_independence (τ : G → F ≃+* F) (h : Function.Injective τ)
    (s : Finset G) (f : G → V) (hz : ∀ a, ∑ i ∈ s, τ i a • f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have ht (b a : F) : ∑ j ∈ s, τ j a • ((τ j b - τ i b) • f j) = 0 := by
      have he := hz (a*b)
      have he' := congrArg (fun z : V => τ i b • z) (hz a)
      simp only [sum_insert hi,map_mul,smul_add,smul_sum,smul_zero,smul_smul] at he he'
      rw [mul_comm (τ i b)] at he'
      simp only [sub_smul,smul_sub,smul_smul,sum_sub_distrib]
      simp_rw [mul_comm (τ i b)] at he'
      exact sub_eq_zero.mpr (add_left_cancel (he.trans he'.symm))
    have hs (j) (hj : j ∈ s) : f j = 0 := by
      have hn : τ j ≠ τ i := fun e => hi (h e ▸ hj)
      obtain ⟨b,hb⟩ := Function.ne_iff.mp (show (τ j : F → F) ≠ τ i from
        fun he => hn (RingEquiv.ext (congrFun he)))
      exact (smul_eq_zero.mp (ih _ (ht b) _ hj)).resolve_left (sub_ne_zero.mpr hb)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have he := hz 1
      simpa only [sum_insert hi,map_one,one_smul,sum_eq_zero hs,add_zero] using he
    exact hs j hj

theorem invariant_vector [Group G] [Fintype G] (τ : G → F ≃+* F) (h : Function.Injective τ)
    (T : G → V ≃+ V) (hm : ∀ g j x, T g (T j x) = T (g*j) x)
    (hs : ∀ g a x, T g (a • x) = τ g a • T g x)
    (x : V) (hx : x ≠ 0) : ∃ y : V, y ≠ 0 ∧ ∀ g, T g y = y := by
  classical
  have ht : ∃ a : F, ∑ g, T g (a • x) ≠ 0 := by
    by_contra! he
    simp only [hs] at he
    exact hx ((T 1).injective ((automorphism_independence τ h univ (fun g => T g x)
      he 1 (mem_univ 1)).trans (map_zero _).symm))
  obtain ⟨a,ha⟩ := ht
  refine ⟨_,ha,fun g => ?_⟩
  simp only [map_sum,hm]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun j => T j (a • x))

end

/-! ## A canonical divisor invariant under a finite group of semilinear automorphisms -/

open Module TauCeti TauCeti.AlgebraicGeometry
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
variable {G L C : Type*} [Group G] [Field L] [Field C] [Algebra C L]
    (τ : G →* (L ≃+* L)) (σ : G → (C ≃+* C))
    (h : ∀ g c, τ g (algebraMap C L c) = algebraMap C L (σ g c))

def forms (g : G) : ↥(weilDifferentialSpace C L) ≃+ ↥(weilDifferentialSpace C L) :=
  (weilDifferentialSpaceEquivOfRingEquiv (σ g) (τ g) (h g)).toAddEquiv

def movingPlace (g : G) := Place.equivOfRingEquiv (σ g) (τ g) (h g)

theorem movingPlace_mul (g j : G) (P : Place C L) :
    movingPlace τ σ h g (movingPlace τ σ h j P) = movingPlace τ σ h (g*j) P := by
  apply Place.ext
  apply Valuation.ext
  intro x
  simp only [movingPlace,Place.valuation_equivOfRingEquiv]
  rw [map_mul]
  rfl

theorem forms_val (g : G) (ω : ↥(weilDifferentialSpace C L)) :
    (forms τ σ h g ω).val =
      repartitionDualEquivOfRingEquiv (σ g) (τ g) (h g) ω.val :=
  coe_weilDifferentialSpaceEquivOfRingEquiv_apply _ _ _ _

theorem forms_mul (g j : G) (ω : ↥(weilDifferentialSpace C L)) :
    forms τ σ h g (forms τ σ h j ω) = forms τ σ h (g*j) ω := by
  let a (i : G) := (repartitionSpaceEquivOfRingEquiv (σ i) (τ i) (h i)).symm
  have ha (b : ↥(repartitionSpace C L)) : a j (a g b) = a (g*j) b := by
    apply Subtype.ext
    funext P
    simp only [a,coe_repartitionSpaceEquivOfRingEquiv_symm_apply]
    change (τ j).symm ((τ g).symm (b.val (movingPlace τ σ h g (movingPlace τ σ h j P)))) =
      (τ (g*j)).symm (b.val (movingPlace τ σ h (g*j) P))
    rw [movingPlace_mul,map_mul]
    rfl
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  simp only [forms_val,repartitionDualEquivOfRingEquiv_apply_apply]
  change σ g (σ j (ω.val (a j (a g b)))) = σ (g*j) (ω.val (a (g*j) b))
  rw [ha]
  apply (algebraMap C L).injective
  rw [← h,← h,← h,map_mul]
  rfl

theorem invariant_canonical [Fintype G] (hi : Function.Injective τ)
    (hL : IsFunctionField C L) (hl : IsIntegrallyClosedIn C L) :
    ∃ D : Divisor C L, Divisor.degree D = 2*genus C L - 2 ∧
      ∀ g, Finsupp.domCongr (movingPlace τ σ h g) D = D := by
  let _ := weilDifferentialSpaceModule hL
  have hs (g : G) (a : L) (ω : ↥(weilDifferentialSpace C L)) :
      forms τ σ h g (a • ω) = τ g a • forms τ σ h g ω := by
    apply Subtype.ext
    rw [forms_val,coe_weilDifferentialSpaceModule_smul,coe_weilDifferentialSpaceModule_smul,forms_val]
    exact repartitionDualEquivOfRingEquiv_repartitionDualMul (σ g) (τ g) (h g) hL hL a ω
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hL)
  obtain ⟨y,hy,he⟩ := invariant_vector τ hi (forms τ σ h) (forms_mul τ σ h) hs
    ⟨x,hx⟩ (fun e => hx' (congrArg Subtype.val e))
  have hy' : y.val ≠ 0 := fun e => hy (Subtype.ext e)
  refine ⟨_,degree_weilDifferentialDivisor hL hl y.property hy',fun g => ?_⟩
  exact (weilDifferentialDivisor_repartitionDualEquivOfRingEquiv (σ g) (τ g) (h g) hL hL hl hl
    y.property hy').symm.trans (weilDifferentialDivisor_congr hL hl
      ((forms_val τ σ h g y).symm.trans (congrArg Subtype.val (he g))) _ _ _ _)

end

/-! ## Periods of places control degrees of invariant divisors -/

section
open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}

abbrev Extends (τ : L ≃+* L) (σ : C ≃+* C) : Prop :=
  ∀ c, τ (algebraMap C L c) = algebraMap C L (σ c)

theorem restrict_motion {U : Type*} [Field U] (R : Type*) [Field R] [Algebra R U] (η : U ≃+* U)
    (h : ∀ x, x ∈ Set.range (algebraMap R U) ↔ η x ∈ Set.range (algebraMap R U)) :
    ∃ ρ : R ≃+* R, Extends η ρ := by
  choose f hf using (fun c => (h (algebraMap R U c)).mp ⟨c,rfl⟩)
  have hi := (algebraMap R U).injective
  let g : R →+* R :=
    { toFun := f
      map_one' := hi (by rw [hf,map_one,map_one])
      map_zero' := hi (by rw [hf,map_zero,map_zero])
      map_add' a b := hi (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_mul' a b := hi (by rw [hf,map_mul,map_mul,map_mul,hf,hf]) }
  have hs : Surjective g := by
    intro d
    obtain ⟨a,ha⟩ := (h (η.symm (algebraMap R U d))).mpr (by rw [η.apply_symm_apply];exact ⟨d,rfl⟩)
    exact ⟨a,hi (show algebraMap R U (f a) = _ by rw [hf,ha,η.apply_symm_apply])⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,fun c => (hf c).symm⟩

theorem Extends.pow (h : Extends τ σ) (i : ℕ) : Extends (τ^i) (σ^i) := by
  intro c
  rw [RingAut.coe_pow,RingAut.coe_pow]
  exact ((show Semiconj (algebraMap C L) σ τ from fun a => (h a).symm).iterate_right i c).symm

theorem Extends.symm (h : Extends τ σ) : Extends τ.symm σ.symm := by
  intro c
  apply τ.injective
  rw [τ.apply_symm_apply,h,σ.apply_symm_apply]

theorem Extends.trans {A : Type*} [Field A] [Algebra A C] [Algebra A L] [IsScalarTower A C L]
    {δ : A ≃+* A} (h : Extends τ σ) (he : Extends σ δ) : Extends τ δ := by
  intro c
  rw [IsScalarTower.algebraMap_apply A C L,h,he,← IsScalarTower.algebraMap_apply]

def FixesPlace (τ : L ≃+* L) (Q : Place C L) : Prop :=
  ∀ y, Q.valuation (τ y) = Q.valuation y

theorem fixes_of_period (h : Extends τ σ) (P : Place C L) (i : ℕ)
    (he : (Place.equivOfRingEquiv σ τ h)^[i] P = P) : FixesPlace (τ^i) P := by
  have hf (j : ℕ) (x : L) :
      ((Place.equivOfRingEquiv σ τ h)^[j] P).valuation ((τ^j) x) = P.valuation x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',Place.valuation_equivOfRingEquiv,pow_succ',
        RingAut.mul_apply,τ.symm_apply_apply,ih]
  intro y
  have hh := hf i y
  rwa [he] at hh

theorem invariant_degree (h : Extends τ σ) (D : Divisor C L)
    (he : Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D = D) {m k : ℕ}
    (hi : ∀ P : Place C L, ∀ i : ℕ, FixesPlace (τ^i) P → m ∣ i * (k * P.degree)) :
    (m : ℤ) ∣ k * Divisor.degree D := by
  let f := Place.equivOfRingEquiv σ τ h
  have hd (P : Place C L) : D (f P) = D P := by
    have hh := DFunLike.congr_fun he (f P)
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply] at hh
    exact hh.symm.trans (congrArg D (f.symm_apply_apply _))
  rw [Divisor.degree_eq_sum_support,Finset.mul_sum]
  apply orbit_divides f.injective
  · intro P
    rw [hd,Place.degree_equivOfRingEquiv σ τ h P]
  · intro P _ n hn
    have ha : (m : ℤ) ∣ (n:ℤ) * ((k:ℤ) * P.degree) := by
      exact_mod_cast hi P n (fixes_of_period h P n hn)
    convert dvd_mul_of_dvd_left ha (D P) using 1
    ring
  · intro P hp
    rw [Finsupp.mem_support_iff,hd]
    exact Finsupp.mem_support_iff.mp hp

theorem genus_index (h : Extends τ σ) (hf : IsOfFinOrder τ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {m k : ℕ}
    (hi : ∀ P : Place C L, ∀ i : ℕ, FixesPlace (τ^i) P → m ∣ i * (k * P.degree)) :
    (m : ℤ) ∣ k * (2*(genus C L : ℤ) - 2) := by
  let G := Subgroup.zpowers τ
  let _ := hf.finite_zpowers
  let _ := Fintype.ofFinite G
  have hr (g : G) : ∃ a : C ≃+* C, Extends g.val a := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hf.mem_powers_iff_mem_zpowers.mpr g.property)
    exact ⟨σ^i,hi ▸ h.pow i⟩
  choose a ha using hr
  obtain ⟨D,hd,hm⟩ := invariant_canonical G.subtype a ha Subtype.val_injective hL hl
  let t : G := ⟨τ,Subgroup.mem_zpowers _⟩
  rw [← hd]
  exact invariant_degree (ha t) D (hm t) hi

end

/-! ## Translation on a finite set of geometric embeddings forces divisibility -/

open Module Function

theorem translated_card {I A : Type*} [Finite I] [AddGroup A] (f : I → I)
    (hi : Injective f) (g : I → A) (a : A) (h : ∀ i, g (f i) = g i + a) :
    addOrderOf a ∣ Nat.card I := by
  let _ := Fintype.ofFinite I
  have he (x : I) (n : ℕ) : g (f^[n] x) = g x + n • a := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',h,ih,add_assoc,succ_nsmul]
  have hn (x : I) (n : ℕ) (hx : f^[n] x = x) : (addOrderOf a : ℤ) ∣ (n:ℤ) * 1 := by
    rw [mul_one]
    have hh := he x n
    rw [hx] at hh
    have ha : n • a = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
    exact_mod_cast addOrderOf_dvd_of_nsmul_eq_zero ha
  have hh := orbit_divides (s := Finset.univ) hi (fun _ => 1) (fun _ => rfl) (fun x _ => hn x)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

variable {F R L : Type*} [Field F] [Field R] [Field L] [Algebra F R] [Algebra F L]
    {δ : F ≃+* F} {d : R ≃+* R} {τ : L ≃+* L}

def embedMove (hd : Extends d δ) (ht : Extends τ δ) (e : R →ₐ[F] L) : R →ₐ[F] L where
  toRingHom := τ.toRingHom.comp (e.toRingHom.comp d.symm.toRingHom)
  commutes' c := by
    change τ (e (d.symm (algebraMap F R c))) = _
    rw [hd.symm,e.commutes,ht,δ.apply_symm_apply]

theorem embedMove_inj (hd : Extends d δ) (ht : Extends τ δ) :
    Injective (embedMove hd ht) := by
  intro e f he
  apply AlgHom.ext
  intro x
  have h : τ (e (d.symm (d x))) = τ (f (d.symm (d x))) := DFunLike.congr_fun he (d x)
  rwa [τ.injective.eq_iff,d.symm_apply_apply] at h

theorem translation_degree [FiniteDimensional F R] [IsAlgClosed L]
    (hd : Extends d δ) (ht : Extends τ δ)
    {A : Type*} [AddGroup A] (g : (R →ₐ[F] L) → A) (a : A)
    (h : ∀ e, g (embedMove hd ht e) = g e + a) :
    addOrderOf a ∣ finrank F R := by
  apply dvd_trans _ (Field.finSepDegree_dvd_finrank F R)
  rw [Field.finSepDegree_eq_of_isAlgClosed F R L]
  exact translated_card _ (embedMove_inj hd ht) g a h

end AWC.Curve
