module

public import AWC.GeometricGroup

/-! # Conjugation of geometric quotients by lifts of a cyclic symmetry -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
variable {P : (geometric K B U →* G) → Prop}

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

end AWC.Arithmetic
