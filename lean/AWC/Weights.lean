module

public import AWC.Reduction

/-! The weighted sum and the ordinary count of weight classes agree. -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction
open scoped Pointwise MonoidAlgebra
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]

/-- Conjugation action on the p-subgroups. -/
instance : MulAction G (PSub p G) where
  smul g Q := ⟨MulAut.conj g • Q.val, Q.property.map _⟩
  one_smul Q := Subtype.ext (show MulAut.conj (1 : G) • Q.val = Q.val by simp)
  mul_smul g h Q := Subtype.ext
    (show MulAut.conj (g*h) • Q.val = MulAut.conj g • MulAut.conj h • Q.val by
      rw [map_mul, mul_smul])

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

theorem weight_term_smul (k : Type u) [Field k] (Q : PSub p G) (g : G) :
    Nat.card (normalizer ((g • Q).val : Set G)) * z k (Local (g • Q).val) =
      Nat.card (normalizer (Q.val : Set G)) * z k (Local Q.val) := by
  let e := MulAut.conj g
  have hq : (g • Q).val = Q.val.comap e.symm.toMonoidHom := by
    rw [val_smul]; exact map_equiv_eq_comap_symm e Q.val
  apply congrArg₂ Nat.mul
  · rw [val_smul, ← map_equiv_normalizer_eq, card_map_of_injective (MulAut.conj g).injective]
  · exact (congrArg (fun R : Subgroup G => z k (Local R)) hq).trans
      (z_congr k (localComapEquiv e.symm.toMonoidHom e.symm.surjective Q.val))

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

theorem mass_eq_weight_card (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    mass p k G = Nat.card G * Nat.card (WeightClass p k G) := by
  classical
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (orbitRel.Quotient G (PSub p G))
  unfold mass WeightClass
  rw [Nat.card_sigma, Finset.mul_sum, orbit_sum (G := G) _ (weight_term_smul k)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : Nat.card (orbit G o.out) * Nat.card (normalizer (o.out.val : Set G)) = Nat.card G := by
    rw [← stabilizer_eq, Nat.card_congr (orbitEquivQuotientStabilizer G o.out)]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  rw [← Nat.mul_assoc, h]
  rfl

theorem holds_iff_card (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Holds p k G ↔ Nat.card (SimpleClass k G) = Nat.card (WeightClass p k G) := by
  rw [Holds, mass_eq_weight_card, Nat.mul_right_inj (Nat.card_pos (α := G)).ne']
  rfl

theorem holds_iff_bijection (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Holds p k G ↔ Nonempty (SimpleClass k G ≃ WeightClass p k G) := by
  rw [holds_iff_card, Finite.card_eq]

end AWC
