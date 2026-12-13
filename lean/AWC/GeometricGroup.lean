module

public import AWC.LiftGroup
public import AWC.ExtendQuotient

/-! # Geometric automorphisms in a finite Galois extension of function fields -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]

def overConj (h : Extends τ θ) (f : Gal(U/B)) : Gal(U/B) :=
  { τ.symm.trans (f.toRingEquiv.trans τ) with
    commutes' := fun x => by
      change τ (f (τ.symm (algebraMap B U x))) = _
      rw [h.symm _,f.commutes,h,θ.apply_symm_apply] }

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
