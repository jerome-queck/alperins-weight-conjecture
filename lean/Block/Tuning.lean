module

public import Block.Balance

/-! # Normalizing the action of an inertia generator -/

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
variable {c d : ℤ}

def Tuned (P : Place C V) (g : Gal(V/F)) (m : ℕ) (z : C) (c : ℤ) : Prop :=
  ∃ x : V, x ≠ 0 ∧ g x = algebraMap C V z * x ∧
    (m : ℤ) * P.ord x = Place.ramificationIdx F P * c

omit [FiniteDimensional F V] in
theorem ord_nonzero (P : Place C V) (c : ℤ) : ∃ y : V, y ≠ 0 ∧ P.ord y = c := by
  by_cases h : c = 0
  · exact ⟨1,one_ne_zero,(P.ord_one).trans h.symm⟩
  obtain ⟨y,hy⟩ := P.ord_surjective c
  exact ⟨y,fun he => h (hy.symm.trans (by rw [he,P.ord_zero])),hy⟩

omit [FiniteDimensional F V] in
theorem Tuned.adjust (h : Tuned P g m z c) (hd : (m : ℤ) ∣ d-c) :
    Tuned P g m z d := by
  obtain ⟨x,hx,he,ho⟩ := h
  obtain ⟨t,ht⟩ := hd
  obtain ⟨y,hy,hv⟩ := ord_nonzero (P.restrict C F) t
  have hy' : algebraMap F V y ≠ 0 := (map_ne_zero _).mpr hy
  refine ⟨x * algebraMap F V y,mul_ne_zero hx hy',?_,?_⟩
  · rw [map_mul,he,g.commutes,mul_assoc]
  rw [P.ord_mul hx hy',Place.ord_algebraMap_restrict C F,hv,mul_add,ho,
    eq_add_of_sub_eq ht]
  ring

theorem Tuned.congr (h : Tuned P g m z c) (h' : Tuned P g m z d)
    (hg : inertia F P = zpowers g) : (m : ℤ) ∣ c-d := by
  obtain ⟨x,hx,he,ho⟩ := h
  obtain ⟨y,hy,hf,hp⟩ := h'
  have hn : algebraMap C V z ≠ 0 := left_ne_zero_of_mul
    (show algebraMap C V z * x ≠ 0 by rw [← he]; exact (map_ne_zero g).mpr hx)
  have hx' : g (x/y) = x/y := by rw [map_div₀,he,hf,mul_div_mul_left _ _ hn]
  obtain ⟨t,ht⟩ := fixed_at hg hx'
  rw [P.ord_div hx hy] at ht
  refine ⟨t,mul_left_cancel₀ (show (Place.ramificationIdx F P : ℤ) ≠ 0 from
    Int.ofNat_ne_zero.mpr (Place.ramificationIdx_pos _ _).ne') ?_⟩
  rw [mul_sub,← ho,← hp,← mul_sub,ht,mul_left_comm]

omit [FiniteDimensional F V] [IsGalois F V] in
theorem Tuned.move (h : Tuned P g m z c) (f : Gal(V/F)) :
    Tuned (f • P) (f*g*f⁻¹) m z c := by
  obtain ⟨x,hx,he,ho⟩ := h
  refine ⟨f x,(map_ne_zero f).mpr hx,?_,?_⟩
  · change f (g (f.symm (f x))) = _
    rw [f.symm_apply_apply,he,map_mul,show f (algebraMap C V z) = _ from
      (f.restrictScalars C).commutes z]
  rw [Place.ord_smul,f.symm_apply_apply,Place.ramificationIdx_smul,ho]

end AWC.Block.Marked
