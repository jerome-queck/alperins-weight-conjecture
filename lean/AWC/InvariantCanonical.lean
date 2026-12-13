module

public import AWC.SemilinearSum
public import TauCeti.FieldTheory.FunctionField.Differential.Equiv

/-! # A canonical divisor invariant under a finite group of semilinear automorphisms -/

@[expose] public section
noncomputable section
namespace AWC.Curve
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

end AWC.Curve
