module

public import AWC.ExtendedSymmetry

/-! # Degree, group and exact constants of the quotient field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]
variable {E : Type} [Field E] [Algebra B E] [Algebra E U] [IsScalarTower B E U]
    [Algebra R E] [IsScalarTower R E U]
    {φ : geometric K B U →* G} {ψ : Gal(U/E) →* G}

theorem core_congr {H : Type*} [Group H] (e : H ≃* G) (h : CoreFree p G) :
    CoreFree p H := by
  intro P hn hp
  apply (P.map_eq_bot_iff_of_injective (f:=e.toMonoidHom) e.injective).mp
  exact h _ (hn.map e.toMonoidHom e.surjective) (hp.map _)

variable [FiniteDimensional E U] [IsGalois E U]

def quotientAut (ho : Surjective ψ) : Gal((fixedField ψ.ker)/E) ≃* G :=
  (IsGalois.normalAutEquivQuotient ψ.ker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ ho)

theorem quotientAut_apply (ho : Surjective ψ) (g : Gal(U/E)) :
    quotientAut ho (AlgEquiv.restrictNormalHom (fixedField ψ.ker) g) = ψ g := by
  rw [← IsGalois.normalAutEquivQuotient_apply,quotientAut,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  rfl

theorem quotient_degree (ho : Surjective ψ) :
    finrank E (fixedField ψ.ker) = Nat.card G := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (quotientAut ho).toEquiv

omit [FiniteDimensional E U] [IsGalois E U] [Algebra K B] [IsScalarTower K B U] in
theorem Enlarges.exact_constants [FiniteDimensional K R] (a : Constants M K R)
    (d : Enlarges (forget B E U) M φ ψ) : IsIntegrallyClosedIn R (fixedField ψ.ker) := by
  let _ : IsScalarTower R (fixedField ψ.ker) U := IsScalarTower.to₁₃₄ R E (fixedField ψ.ker) U
  refine ⟨(algebraMap R (fixedField ψ.ker)).injective,fun {x} => ⟨fun h => ?_,?_⟩⟩
  · have hx : IsIntegral R (x.val : U) :=
      h.map (IsScalarTower.toAlgHom R (fixedField ψ.ker) U)
    have ht : IsAlgebraic K (x.val : U) :=
      (isIntegral_trans (R:=K) _ hx).isAlgebraic
    have hm : ∀ g ∈ M, g x.val = x.val := by
      intro g hg
      have he : g ∈ (forget B E U).range := by
        rw [d.full]; exact (le_sup_right : M ≤ geometric K B U ⊔ M) hg
      obtain ⟨f,rfl⟩ := he
      exact (mem_fixedField_iff _ _).mp x.property f (d.kills f hg)
    obtain ⟨r,hr⟩ := (a _).mpr ⟨ht,hm⟩
    exact ⟨r,Subtype.ext (show algebraMap (fixedField ψ.ker) U (algebraMap R (fixedField ψ.ker) r) = x.val by
      rwa [← IsScalarTower.algebraMap_apply])⟩
  rintro ⟨r,rfl⟩
  exact isIntegral_algebraMap

end AWC.Arithmetic
