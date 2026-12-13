module

public import AWC.SpherePoint
public import AWC.PlaceStabilizer

/-! # A local test for generation of inertia -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Arithmetic Subgroup
variable {V : Type} [Field V] [Algebra Base V] [Algebra ℂ V] [IsScalarTower ℂ Base V]
    [FiniteDimensional Base V] {q : Option ℂ} {P : Place ℂ V} {g : Gal(V/Base)}

theorem inertia_norm (hg : g ∈ inertia Base P) :
    ∃ x : V, x ≠ 0 ∧ g x = x ∧ P.ord x = Nat.card (zpowers g) := by
  classical
  obtain ⟨u,hu⟩ := P.ord_surjective 1
  have hn : u ≠ 0 := by rintro rfl;rw [Place.ord_zero] at hu;exact zero_ne_one hu
  let _ := Fintype.ofFinite (zpowers g)
  have hh (σ : zpowers g) : P.ord (σ.val u) = 1 := by
    have hfix : σ.val ∈ inertia Base P := (zpowers_le.mpr hg) σ.property
    rw [Place.ord_def,(inertia_iff.mp hfix).1,← Place.ord_def,hu]
  have he (σ : zpowers g) : σ.val u ≠ 0 := (_root_.map_ne_zero _).mpr hn
  refine ⟨∏ σ : zpowers g, σ.val u,Finset.prod_ne_zero_iff.mpr (fun σ _ => he σ),?_,?_⟩
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g,mem_zpowers g⟩ : zpowers g)) _ _ fun _ => rfl
  rw [P.ord_prod _ (fun σ _ => he σ)]
  simp [hh,Nat.card_eq_fintype_card]

theorem inertia_by_division [IsGalois Base V] (hp : P.restrict ℂ Base = point q)
    (hg : g ∈ inertia Base P)
    (hd : ∀ x, g x = x → P.valuation x < 1 →
      P.valuation (x / algebraMap Base V (param q)) ≤ 1) :
    inertia Base P = zpowers g := by
  apply Eq.symm
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hg)
  obtain ⟨x,hx,hfix,ho⟩ := inertia_norm hg
  have hv : P.valuation x < 1 := (P.valuation_lt_one_iff_ord_pos hx).mpr
    (by rw [ho];exact_mod_cast Nat.card_pos)
  have h := P.mem_integers_iff_ord_nonneg.mp (P.mem_integers_iff.mpr (hd x hfix hv))
  rw [P.ord_div hx ((_root_.map_ne_zero _).mpr (param_ne q)),Place.ord_algebraMap_restrict ℂ Base P,
    hp,param_ord,mul_one,ho] at h
  rw [inertia_card]
  omega

end AWC.Sphere
