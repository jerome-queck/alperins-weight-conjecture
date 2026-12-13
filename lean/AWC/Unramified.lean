module

public import AWC.SplitReductions

/-! # Galois comparison for a splitting field with separable reduction -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Polynomial
variable {K L S T Γ : Type*} [Field K] [Field L] [Algebra K L]
    [Field S] [Field T] [Algebra S T]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}
    {r : Reduction v S} {s : Reduction w T}
namespace Prolongation
variable (P : Prolongation r s) {q : (v.valuationSubring)[X]}


variable [FiniteDimensional K L]
include P

theorem preserves (hs : Spherical v) (ho : Surjective v) (g : Gal(L/K)) :
    Preserves w g := by
  have h : w.comap g.toRingEquiv.toRingHom = w :=
    unique_extension hs ho (fun b => by
      change w (g (algebraMap K L b)) = _
      rw [g.commutes,P.over]) P.over
  exact fun x => DFunLike.congr_fun h x

variable [IsGalois K L]
theorem compare_action (hs : Spherical v) (ho : Surjective v)
    (hi : Injective (P.action (P.preserves hs ho))) :
    IsGalois S T ∧ Bijective (P.action (P.preserves hs ho)) := by
  let _ := P.finite ho
  have he : Nat.card Gal(T/S) = finrank S T := by
    refine le_antisymm (by rw [Nat.card_eq_fintype_card];exact AlgEquiv.card_le) ?_
    rw [P.degree hs ho,← IsGalois.card_aut_eq_finrank K L]
    exact Nat.card_le_card_of_injective _ hi
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ he,
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩⟩
  rw [IsGalois.card_aut_eq_finrank K L,he,P.degree hs ho]

theorem unramified (hs : Spherical v) (ho : Surjective v) (hm : q.Monic)
    [IsSplittingField K L (q.map v.valuationSubring.subtype)] (hf : (q.map r.hom).Separable) :
    IsSplittingField S T (q.map r.hom) ∧ Bijective (P.action (P.preserves hs ho)) := by
  let g := q.map v.valuationSubring.subtype
  let f := q.map r.hom
  let a := P.action (P.preserves hs ho)
  have hh (σ : Gal(L/K)) (ha : ∀ y ∈ f.rootSet T, a σ y = y) : σ = 1 := by
    have h : σ.toAlgHom = (1 : Gal(L/K)).toAlgHom :=
      AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L g) fun _ hx =>
        P.acts_on_roots hm (IsSplittingField.splits L g) hf σ (P.preserves hs ho σ) ha hx
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hi : Injective a := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro σ hσ
    have he : a σ = 1 := hσ
    exact Subgroup.mem_bot.mpr (hh σ fun y _ => by rw [he];rfl)
  obtain ⟨hg,hb⟩ := P.compare_action hs ho hi
  let _ := P.finite ho
  let F := IntermediateField.adjoin S (f.rootSet T)
  have he : F.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    obtain ⟨τ,rfl⟩ := hb.surjective σ
    have ht := hh τ fun y hy => (F.mem_fixingSubgroup_iff _).mp hσ y
      (IntermediateField.subset_adjoin _ _ hy)
    rw [ht,map_one]
    exact Subgroup.one_mem _
  refine ⟨isSplittingField_iff_intermediateField.mpr
    ⟨P.splits_residue hm (IsSplittingField.splits L g),?_⟩,hb⟩
  change F = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup F,he,IntermediateField.fixedField_bot]

end Prolongation
end AWC.Valued
