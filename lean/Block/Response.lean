module

public import Block.Torus

/-! # The residue of the ratio along inertia -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {C F V : Type} [Field C] [Field F] [Field V] [Algebra C V] [Algebra F V]
    [Algebra C F] [IsScalarTower C F V] [FiniteDimensional F V]
    {m : ℕ} {g : Gal(V/F)} {P : Place C V} {z : C} {c : ℤ} {x y : V}

def Response (P : Place C V) (g : Gal(V/F)) (m : ℕ) (z : C) (c : ℤ) : Prop :=
  ∃ y : V, y ≠ 0 ∧ (m : ℤ) * P.ord y = Place.ramificationIdx F P * c ∧
    P.valuation (g y / y - algebraMap C V z) < 1

theorem ratio (hg : g ∈ inertia F P) (hx : x ≠ 0) (hy : y ≠ 0) (ho : P.ord y = P.ord x) :
    P.valuation (g y/y - g x/x) < 1 := by
  have ha := inertia_iff.mp hg
  have hu : P.valuation (y/x) = 1 := by
    rw [map_div₀,(P.ord_eq_iff_valuation_eq_exp_neg hy).mp ho,
      ← (P.ord_eq_iff_valuation_eq_exp_neg hx).mp rfl,div_self (P.valuation.ne_zero_iff.mpr hx)]
  have hv : P.valuation (g x/y) = 1 := by
    rw [map_div₀,ha.1,← inv_inj,inv_div,← map_div₀,hu,inv_one]
  have he : g y/y - g x/x = (g (y/x) - y/x) * (g x/y) := by
    have h : g x ≠ 0 := (map_ne_zero g).mpr hx
    rw [map_div₀]
    field_simp
  rw [he,map_mul,hv,mul_one]
  exact ha.2 _ hu.le

omit [FiniteDimensional F V] [Algebra C F] [IsScalarTower C F V] in
theorem Tuned.response (h : Tuned P g m z c) : Response P g m z c := by
  obtain ⟨x,hx,he,ho⟩ := h
  refine ⟨x,hx,ho,?_⟩
  rw [he,mul_div_cancel_right₀ _ hx,sub_self,map_zero]
  exact zero_lt_one

theorem Response.test (h : Response P g m z c) (hg : g ∈ inertia F P) (hm : m ≠ 0)
    (hy : y ≠ 0) (ho : (m : ℤ) * P.ord y = Place.ramificationIdx F P * c) :
    P.valuation (g y / y - algebraMap C V z) < 1 := by
  obtain ⟨x,hx,he,hv⟩ := h
  have hr := ratio hg hy hx (mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hm) (he.trans ho.symm))
  have hh := P.valuation.map_sub_lt hv hr
  rwa [sub_sub_sub_cancel_left] at hh

theorem Response.unique {z' : C} (h : Response P g m z c) (h' : Response P g m z' c)
    (hg : g ∈ inertia F P) (hm : m ≠ 0) : z = z' := by
  obtain ⟨x,hx,ho,hv⟩ := h
  exact P.eq_of_valuation_sub_lt_one hv (h'.test hg hm hx ho)

end AWC.Block.Marked
