module

public import AWC.JointNormal
public import AWC.RealizeByCard

/-! # Enlarging an unramified cover without losing homomorphisms -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets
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

end AWC.Arithmetic
