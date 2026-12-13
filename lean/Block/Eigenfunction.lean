module

public import Block.Saturation

/-! # Character eigenfunctions and orders of fixed elements -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V]
    {m r : ℕ} {g : Gal(V/F)} {P : Place C V} {z : C} {x : V}

theorem fixed_dvd (h : ∀ g ∈ inertia F P, g x = x) :
    (Place.ramificationIdx F P : ℤ) ∣ P.ord x := by
  have hx : x ∈ Place.inertiaField F P := by
    rw [← fixedField_fixingSubgroup (Place.inertiaField F P),mem_fixedField_iff]
    exact h
  let y : Place.inertiaField F P := ⟨x,hx⟩
  change _ ∣ P.ord (algebraMap (Place.inertiaField F P) V y)
  rw [Place.ord_algebraMap_restrict C (Place.inertiaField F P),Place.ramificationIdx_inertiaField]
  exact dvd_mul_right _ _

omit [IsGalois F V] in
theorem eigenfunction (χ : Gal(V/F) →* V) (hn : ∀ g, χ g ≠ 0) (hc : ∀ g h : Gal(V/F), g (χ h) = χ h) :
    ∃ x : V, x ≠ 0 ∧ ∀ g, g x = χ g * x := by
  let _ := Fintype.ofFinite Gal(V/F)
  have hi : LinearIndependent V (fun g : Gal(V/F) => (g : V → V)) :=
    LinearIndependent.comp (ι' := Gal(V/F)) (linearIndependent_monoidHom V V) (fun g => g)
      (fun _ _ h => by ext; exact DFunLike.ext_iff.1 h _)
  let u : V → V := ∑ g : Gal(V/F), χ g • (g : V → V)
  have hu : u ≠ 0 := fun h => hn 1 ((linearIndependent_iff'.mp hi) _ χ h 1 (Finset.mem_univ _))
  obtain ⟨a,ha⟩ : ∃ a, u a ≠ 0 := not_forall.mp fun h => hu (funext h)
  refine ⟨(u a)⁻¹,inv_ne_zero ha,fun g => ?_⟩
  have he : χ g * g (u a) = u a := by
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro h
    change χ g * g (χ h * h a) = χ (g*h) * (g*h) a
    rw [map_mul,map_mul,hc,AlgEquiv.mul_apply,mul_assoc]
  rw [map_inv₀,← inv_inj,inv_inv,mul_inv_rev,inv_inv,← div_eq_mul_inv,eq_div_iff (hn g),
    mul_comm,he]

def evalRoot (V : Type) [Field V] [Algebra C V] (m : ℕ) : rootsOfUnity m C →* V :=
  (algebraMap C V).toMonoidHom.comp ((Units.coeHom C).comp (rootsOfUnity m C).subtype)

theorem root_eigen (χ : Gal(V/F) →* rootsOfUnity m C) :
    ∃ (x : V) (b : F), x ≠ 0 ∧ algebraMap F V b = x^m ∧
      ∀ g, g x = algebraMap C V ((χ g).val : C) * x := by
  have hc (g : Gal(V/F)) (c : C) : g (algebraMap C V c) = algebraMap C V c :=
    (g.restrictScalars C).commutes _
  obtain ⟨x,hx,he⟩ := eigenfunction ((evalRoot V m).comp χ)
    (fun g => (map_ne_zero (algebraMap C V)).mpr (Units.ne_zero (χ g).val)) (fun g _ => hc g _)
  change ∀ g, g x = algebraMap C V ((χ g).val : C) * x at he
  have h : x^m ∈ (⊥ : IntermediateField F V) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro g
    have hm : ((χ g).val : C)^m = 1 :=
      congrArg (fun t : Cˣ => (t : C)) ((mem_rootsOfUnity _ _).mp (χ g).property)
    rw [map_pow,he,mul_pow,← map_pow,hm,map_one,one_mul]
  obtain ⟨b,hb⟩ := mem_bot.mp h
  exact ⟨x,b,hx,hb,he⟩

end AWC.Block.Marked
