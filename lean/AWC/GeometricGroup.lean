-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SmallStabilizer
public import AWC.IndexDivisor

/-! # Geometric symmetry groups of Galois covers -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic

/-! ## Extension of a quotient by killing a stabilizing p-subgroup -/

section
open Function Subgroup MulAction
variable {G J Λ Θ X : Type*} [Group G] [Group J] [Group Λ] [Group Θ]
    {p b j : ℕ}
variable {M N : Subgroup J} [N.Normal] {φ : N →* G} {ι : Λ →* J}

def Invariant (φ : N →* G) (M : Subgroup J) : Prop :=
  ∀ x ∈ M, ∀ y : N, φ (MulAut.conjNormal x y) = φ y

theorem Invariant.kills (hi : Invariant φ M) (ho : Surjective φ)
    (hc : CoreFree p G) (hp : IsPGroup p M) (x : N) (hx : x.val ∈ M) : φ x = 1 := by
  let L := M.comap N.subtype
  have hl : IsPGroup p L := hp.comap_of_injective _ N.subtype_injective
  have he : L.map φ ≤ center G := by
    rintro _ ⟨z,hz,rfl⟩
    apply mem_center_iff.mpr
    intro g
    obtain ⟨y,rfl⟩ := ho g
    have hr := hi z.val hz y
    rw [MulAut.conjNormal_val,MulAut.conj_apply,map_mul,map_mul,map_inv] at hr
    exact (mul_inv_eq_iff_eq_mul.mp hr).symm
  have hz := hc _ (normal_of_le_center he) (hl.map φ)
  have h : φ x ∈ L.map φ := ⟨x,hx,rfl⟩
  rwa [hz,mem_bot] at h

structure Enlarges (ι : Λ →* J) (M : Subgroup J) (φ : N →* G) (ψ : Λ →* G) : Prop where
  full : ι.range = N ⊔ M
  agrees : ∀ (g : Λ) (n : N) (m : M), ι g = n.val*m.val → ψ g = φ n

theorem decompose (h : ι.range = N ⊔ M) (g : Λ) :
    ∃ (n : N) (m : M), ι g = n.val*m.val := by
  have ht : ι g ∈ N ⊔ M := by rw [← h];exact ⟨g,rfl⟩
  obtain ⟨n,hn,m,hm,he⟩ := mem_sup_of_normal_left.mp ht
  exact ⟨⟨n,hn⟩,⟨m,hm⟩,he.symm⟩

theorem enlarge (h : ι.range = N ⊔ M) (hi : Invariant φ M) (ho : Surjective φ)
    (hc : CoreFree p G) (hp : IsPGroup p M) : ∃ ψ, Enlarges ι M φ ψ := by
  choose n m he using decompose h
  have heq (g : Λ) (x : N) (y : M) (e : ι g = x.val*y.val) : φ (n g) = φ x := by
    have ht : (x⁻¹*n g).val = y.val*(m g).val⁻¹ := by
      rw [Subgroup.coe_mul,Subgroup.coe_inv,eq_mul_inv_iff_mul_eq,mul_assoc,← he,e,inv_mul_cancel_left]
    have hk := hi.kills ho hc hp (x⁻¹*n g) (by rw [ht];exact M.mul_mem y.property (M.inv_mem (m g).property))
    rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hk
  refine ⟨{ toFun := fun g => φ (n g)
            map_one' := (heq 1 1 1 (by simp)).trans (map_one _)
            map_mul' := ?_ },h,heq⟩
  intro g f
  rw [heq (g*f) (n g * MulAut.conjNormal (m g).val (n f)) (m g * m f) (by
    rw [map_mul,he,he,Subgroup.coe_mul,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group),map_mul,hi _ (m g).property]

namespace Enlarges
variable {ψ : Λ →* G} (h : Enlarges ι M φ ψ)
include h
omit [N.Normal]

theorem on_normal (x : Λ) (n : N) (he : ι x = n.val) : ψ x = φ n :=
  h.agrees x n 1 (by simpa using he)

theorem kills (x : Λ) (hx : ι x ∈ M) : ψ x = 1 :=
  (h.agrees x 1 ⟨_,hx⟩ (by simp)).trans (map_one _)

theorem onto (ho : Surjective φ) : Surjective ψ := by
  intro g
  obtain ⟨n,rfl⟩ := ho g
  have ht : n.val ∈ ι.range := by rw [h.full];exact (le_sup_left : N ≤ N ⊔ M) n.property
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,h.on_normal x n hx⟩

end Enlarges

end

/-! ## The finite group lifting a cyclic symmetry of a field -/

section
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}

def liftGroup (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    Subgroup ((U ≃+* U) × zpowers θ) where
  carrier := {g | Extends g.1 g.2.val}
  one_mem' := fun _ => rfl
  mul_mem' {x y} hx hy := by
    intro a
    change x.1 (y.1 _) = algebraMap B U (x.2.val (y.2.val a))
    rw [hy,hx]
  inv_mem' {x} hx := Extends.symm hx

namespace LiftGroup

def proj (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    liftGroup θ U →* zpowers θ :=
  ⟨⟨fun g => g.val.2,rfl⟩,fun _ _ => rfl⟩

def top (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    liftGroup θ U →* (U ≃+* U) :=
  ⟨⟨fun g => g.val.1,rfl⟩,fun _ _ => rfl⟩

def incl (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    Gal(U/B) →* liftGroup θ U where
  toFun g := ⟨(g.toRingEquiv,1),g.commutes⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_inj : Injective (incl θ U) := by
  intro x y h
  exact AlgEquiv.ext (fun z => congrArg (fun g => top θ U g z) h)

theorem exact_seq : (incl θ U).range = (proj θ U).ker := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩;rfl
  intro h
  have he : g.val.2 = 1 := h
  have hg : Extends g.val.1 g.val.2.val := g.property
  rw [he] at hg
  let f : Gal(U/B) := AlgEquiv.ofCommutes g.val.1 hg
  exact ⟨f,Subtype.ext (Prod.ext rfl he.symm)⟩

theorem surj (h : Extends τ θ) : Surjective (proj θ U) := by
  rintro ⟨g,hg⟩
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg
  let x : liftGroup θ U := ⟨(τ,⟨θ,mem_zpowers _⟩),h⟩
  exact ⟨x^k,by rw [map_zpow];exact Subtype.ext (Subgroup.coe_zpow _ _ _)⟩

theorem finite [FiniteDimensional B U] (hf : IsOfFinOrder θ) : Finite (liftGroup θ U) := by
  let _ := hf.finite_zpowers
  exact finite_middle exact_seq

theorem over (g : liftGroup θ U) : Extends (top θ U g) (proj θ U g).val := g.property

theorem power (g : liftGroup θ U) (hf : IsOfFinOrder θ) :
    ∃ j : ℕ, Extends (top θ U g) (θ ^ j) := by
  obtain ⟨j,hj⟩ := hf.mem_powers_iff_mem_zpowers.mpr (proj θ U g).property
  change θ^j = _ at hj
  exact ⟨j,by rw [hj]; exact over g⟩

theorem select [FiniteDimensional B U] (h : Extends τ θ) (hf : IsOfFinOrder θ)
    {H : Subgroup (liftGroup θ U)} (hs : ¬ p^b ∣ H.index) :
    ∃ (j : ℕ) (g : liftGroup θ U), g ∈ H ∧ Extends (top θ U g) (θ ^ j) ∧
      ¬ p^b ∣ j*(H.comap (incl θ U)).index := by
  let _ := hf.finite_zpowers
  let _ := finite (U:=U) hf
  obtain ⟨j,g,hg,he,hd⟩ := small_image exact_seq (surj h) ⟨θ,mem_zpowers _⟩ hs
  refine ⟨j,g,hg,?_,hd⟩
  have ht := over g
  rw [he,Subgroup.coe_pow] at ht
  exact ht

end LiftGroup

end

/-! ## Geometric automorphisms in a finite Galois extension of function fields -/

open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]

def overConj (h : Extends τ θ) (f : Gal(U/B)) : Gal(U/B) :=
  AlgEquiv.ofCommutes (τ.symm.trans (f.toRingEquiv.trans τ)) (fun x => by
      change τ (f (τ.symm (algebraMap B U x))) = _
      rw [h.symm _,f.commutes,h,θ.apply_symm_apply])

@[simp] theorem overConj_apply (h : Extends τ θ) (f : Gal(U/B)) (x : U) :
    overConj h f x = τ (f (τ.symm x)) := rfl

theorem overConj_symm (h : Extends τ θ) (f : Gal(U/B)) :
    overConj h.symm (overConj h f) = f := by
  ext x; simp

theorem overConj_symm' (h : Extends τ θ) (f : Gal(U/B)) :
    overConj h (overConj h.symm f) = f := by
  ext x; simp

theorem algebraic_motion (h : Extends τ β) {x : U} (hx : IsAlgebraic K x) :
    IsAlgebraic K (τ x) :=
  (hx.isIntegral.map_of_comp_eq β.toRingHom τ.toRingHom (RingHom.ext fun z =>
    (h z).symm)).isAlgebraic

def geometric (K B U : Type) [Field K] [Field B] [Field U] [Algebra K U] [Algebra B U] :
    Subgroup Gal(U/B) where
  carrier := {g | ∀ x, IsAlgebraic K x → g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' {f g} hf hg x hx := by rw [AlgEquiv.mul_apply,hg x hx,hf x hx]
  inv_mem' {g} hg x hx := g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

omit [Algebra K B] [IsScalarTower K B U] in
theorem geom_iff {g : Gal(U/B)} :
    g ∈ geometric K B U ↔ ∀ x, IsAlgebraic K x → g x = x := Iff.rfl

omit [Algebra K B] [IsScalarTower K B U] in
theorem geom_over (h : Extends τ θ) (ht : Extends τ β) {g : Gal(U/B)}
    (hg : g ∈ geometric K B U) : overConj h g ∈ geometric K B U := by
  intro x hx
  rw [overConj_apply,geom_iff.mp hg _ (algebraic_motion ht.symm hx),τ.apply_symm_apply]

instance geom_normal : (geometric K B U).Normal where
  conj_mem x hx g := by
    have h : Extends g.toRingEquiv (RingEquiv.refl B) := g.commutes
    exact geom_over h (h.trans (show Extends (RingEquiv.refl B) (RingEquiv.refl K) from
      fun _ => rfl)) hx

def geomConj (h : Extends τ θ) (ht : Extends τ β) : MulAut (geometric K B U) where
  toFun g := ⟨_,geom_over h ht g.property⟩
  invFun g := ⟨_,geom_over h.symm ht.symm g.property⟩
  left_inv _ := Subtype.ext (overConj_symm h _)
  right_inv _ := Subtype.ext (overConj_symm' h _)
  map_mul' x y := by
    apply Subtype.ext;apply AlgEquiv.ext
    intro z
    change τ (x.val (y.val (τ.symm z))) =
      τ (x.val (τ.symm (τ (y.val (τ.symm z)))))
    rw [τ.symm_apply_apply]

omit [Algebra K B] [IsScalarTower K B U] in
@[simp] theorem geomConj_val (h : Extends τ θ) (ht : Extends τ β) (g : geometric K B U) :
    (geomConj h ht g).val = overConj h g.val := rfl

omit [Algebra K B] [IsScalarTower K B U] in
theorem geometric_ext {x y : geometric K B U} (h : ∀ z : U, x.val z = y.val z) : x = y :=
  Subtype.ext (AlgEquiv.ext h)

end AWC.Arithmetic
