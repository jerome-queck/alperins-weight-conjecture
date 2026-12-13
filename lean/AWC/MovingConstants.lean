module

public import AWC.IndexDivisor
public import AWC.ConstantTower

/-! # Lifting periods through a finite extension and restricting to the exact constants -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}

theorem Extends.finite [FiniteDimensional C L] (h : Extends τ σ)
    (hf : IsOfFinOrder σ) : IsOfFinOrder τ := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have he' := h.pow n
  rw [he] at he'
  let g : Gal(L/C) := { τ^n with commutes' := he' }
  let f : Gal(L/C) →* (L ≃+* L) :=
    { toFun := AlgEquiv.toRingEquiv
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hg : f g ^ orderOf g = 1 := by rw [← map_pow,pow_orderOf_eq_one,map_one]
  exact (show IsOfFinOrder (τ^n) from isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,orderOf_pos g,hg⟩).of_pow hn.ne'

variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
    [FiniteDimensional S C] {δ : S ≃+* S}

theorem constant_image (h : Extends τ δ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) (c : C) :
    ∃ d : C, algebraMap C L d = τ (algebraMap C L c) := by
  apply ((hL.of_finiteDimensional (k := S)).isAlgebraic_iff_mem_range_algebraMap hL hl).mp
  have ha := (Algebra.IsIntegral.isIntegral (R := S) c).map (IsScalarTower.toAlgHom S C L)
  exact (ha.map_of_comp_eq δ.toRingHom τ.toRingHom (RingHom.ext fun z => (h z).symm)).isAlgebraic

theorem constant_motion (h : Extends τ δ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) : ∃ σ : C ≃+* C, Extends τ σ := by
  choose f hf using constant_image h hL hl
  have hi := (algebraMap C L).injective
  let g : C →+* C :=
    { toFun := f
      map_one' := hi (by rw [hf,map_one,map_one])
      map_zero' := hi (by rw [hf,map_zero,map_zero])
      map_add' a b := hi (by rw [hf,map_add,map_add,map_add,hf,hf])
      map_mul' a b := hi (by rw [hf,map_mul,map_mul,map_mul,hf,hf]) }
  have hs : Surjective g := by
    intro c
    obtain ⟨a,ha⟩ := constant_image h.symm hL hl c
    exact ⟨a,hi (show algebraMap C L (f a) = _ by rw [hf,ha,τ.apply_symm_apply])⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,fun c => (hf c).symm⟩

variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
    [FiniteDimensional E L] {ρ : E ≃+* E}

omit [FiniteDimensional S C] in
theorem FixesPlace.restrict {P : Place C L} (h : FixesPlace τ P) (he : Extends τ ρ) :
    FixesPlace ρ (Place.restrict S E P) := by
  intro x
  apply (pow_left_inj₀ zero_le zero_le (Place.ramificationIdx_pos E P).ne').mp
  rw [← Place.valuation_algebraMap_restrict,← Place.valuation_algebraMap_restrict,← he,h]

theorem residual_index (h : Extends τ ρ) (hs : Extends ρ δ) (hf : IsOfFinOrder ρ)
    (hL : IsFunctionField C L) (hl : IsIntegrallyClosedIn C L) {m : ℕ}
    (hi : ∀ P : Place S E, ∀ i : ℕ, FixesPlace (ρ^i) P → m ∣ i * P.degree) :
    (m:ℤ) ∣ nu S C L := by
  obtain ⟨a,ha⟩ := constant_motion (h.trans hs) hL hl
  apply genus_index ha (h.finite hf) hL hl (k := finrank S C)
  intro P i hp
  rw [Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict S E P,
    mul_left_comm]
  exact dvd_mul_of_dvd_right (hi _ i (hp.restrict (h.pow i))) _

end AWC.Curve
