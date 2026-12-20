-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Normalizer

/-! Orbit sums and the action of the normalizer on weights. -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction
open scoped Pointwise MonoidAlgebra
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]

theorem val_smul (Q : PSub p G) (g : G) :
    (g • Q).val = Q.val.map (MulAut.conj g).toMonoidHom := rfl

theorem stabilizer_eq (Q : PSub p G) :
    stabilizer G Q = normalizer (Q.val : Set G) := by
  ext g
  rw [mem_stabilizer_iff, Subtype.ext_iff, val_smul]
  have hc : Q.val.map (MulAut.conj g).toMonoidHom =
      Q.val.comap (MulAut.conj g).symm.toMonoidHom := map_equiv_eq_comap_symm (MulAut.conj g) Q.val
  rw [hc]
  rw [← inv_mem_iff (H := normalizer (Q.val : Set G)), mem_normalizer_iff]
  simp only [inv_inv]
  exact ⟨fun h x => (SetLike.ext_iff.mp h x).symm, fun h => SetLike.ext fun x => (h x).symm⟩

/-- Inner conjugation cannot fuse two different module classes at a fixed subgroup. -/
theorem inner_trivial (S : Irrep k G) (g : G) :
    (S.inflate (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective).cls = S.cls := by
  symm
  refine (Irrep.cls_eq_iff _ _).mpr ⟨.mk
    (LinearEquiv.ofLinearMap (S.ρ g) (S.ρ g⁻¹) ?_ ?_) ?_⟩
  · change S.ρ g * S.ρ g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  · change S.ρ g⁻¹ * S.ρ g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  · intro h
    change S.ρ g * S.ρ h = S.ρ (g * h * g⁻¹) * S.ρ g
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]

variable [Finite G]

/-- One subgroup per conjugacy class, then one simple projective isomorphism class
over its normalizer quotient. The remaining stabilizer acts trivially by inner conjugation. -/
abbrev WeightClass (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ o : orbitRel.Quotient G (PSub p G), ProjectiveClasses k (Local o.out.val)

omit [Finite G] in
/-- Orbit-stabilizer formula with an invariant factor, over the natural numbers. -/
theorem orbit_sum {X : Type*} [Finite X] [MulAction G X] [Fintype X]
    [Fintype (orbitRel.Quotient G X)] (w : X → ℕ) (hw : ∀ x : X, ∀ g : G, w (g • x) = w x) :
    ∑ x : X, w x = ∑ o : orbitRel.Quotient G X, Nat.card (orbit G o.out) * w o.out := by
  classical
  let _ (o : orbitRel.Quotient G X) := Fintype.ofFinite (orbit G o.out)
  rw [← (selfEquivSigmaOrbits G X).symm.sum_comp w, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ => ?_
  calc
    _ = ∑ _ : orbit G o.out, w o.out := by
      apply Finset.sum_congr rfl
      intro x _
      change w x.val = w o.out
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
      rw [← hg, hw]
    _ = _ := by simp [Nat.card_eq_fintype_card]

end AWC
