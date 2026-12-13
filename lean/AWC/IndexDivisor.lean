module

public import AWC.InvariantCanonical
public import AWC.OrbitDivides
public import AWC.RRSize

/-! # Periods of places control degrees of invariant divisors -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}

abbrev Extends (τ : L ≃+* L) (σ : C ≃+* C) : Prop :=
  ∀ c, τ (algebraMap C L c) = algebraMap C L (σ c)

theorem Extends.pow (h : Extends τ σ) (i : ℕ) : Extends (τ^i) (σ^i) := by
  intro c
  rw [RingAut.coe_pow,RingAut.coe_pow]
  exact ((show Semiconj (algebraMap C L) σ τ from fun a => (h a).symm).iterate_right i c).symm

theorem Extends.symm (h : Extends τ σ) : Extends τ.symm σ.symm := by
  intro c
  apply τ.injective
  rw [τ.apply_symm_apply,h,σ.apply_symm_apply]

theorem Extends.trans {A : Type*} [Field A] [Algebra A C] [Algebra A L] [IsScalarTower A C L]
    {δ : A ≃+* A} (h : Extends τ σ) (he : Extends σ δ) : Extends τ δ := by
  intro c
  rw [IsScalarTower.algebraMap_apply A C L,h,he,← IsScalarTower.algebraMap_apply]

def FixesPlace (τ : L ≃+* L) (Q : Place C L) : Prop :=
  ∀ y, Q.valuation (τ y) = Q.valuation y

theorem fixes_of_period (h : Extends τ σ) (P : Place C L) (i : ℕ)
    (he : (Place.equivOfRingEquiv σ τ h)^[i] P = P) : FixesPlace (τ^i) P := by
  have hf (j : ℕ) (x : L) :
      ((Place.equivOfRingEquiv σ τ h)^[j] P).valuation ((τ^j) x) = P.valuation x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',Place.valuation_equivOfRingEquiv,pow_succ',
        RingAut.mul_apply,τ.symm_apply_apply,ih]
  intro y
  have hh := hf i y
  rwa [he] at hh

theorem invariant_degree (h : Extends τ σ) (D : Divisor C L)
    (he : Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D = D) {m k : ℕ}
    (hi : ∀ P : Place C L, ∀ i : ℕ, FixesPlace (τ^i) P → m ∣ i * (k * P.degree)) :
    (m : ℤ) ∣ k * Divisor.degree D := by
  let f := Place.equivOfRingEquiv σ τ h
  have hd (P : Place C L) : D (f P) = D P := by
    have hh := DFunLike.congr_fun he (f P)
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_apply] at hh
    exact hh.symm.trans (congrArg D (f.symm_apply_apply _))
  rw [Divisor.degree_eq_sum_support,Finset.mul_sum]
  apply orbit_divides f.injective
  · intro P
    rw [hd,Place.degree_equivOfRingEquiv σ τ h P]
  · intro P n hn
    have ha : (m : ℤ) ∣ (n:ℤ) * ((k:ℤ) * P.degree) := by
      exact_mod_cast hi P n (fixes_of_period h P n hn)
    convert dvd_mul_of_dvd_left ha (D P) using 1
    ring
  · intro P hp
    rw [Finsupp.mem_support_iff,hd]
    exact Finsupp.mem_support_iff.mp hp

theorem genus_index (h : Extends τ σ) (hf : IsOfFinOrder τ) (hL : IsFunctionField C L)
    (hl : IsIntegrallyClosedIn C L) {m k : ℕ}
    (hi : ∀ P : Place C L, ∀ i : ℕ, FixesPlace (τ^i) P → m ∣ i * (k * P.degree)) :
    (m : ℤ) ∣ k * (2*(genus C L : ℤ) - 2) := by
  let G := Subgroup.zpowers τ
  let _ := hf.finite_zpowers
  let _ := Fintype.ofFinite G
  have hr (g : G) : ∃ a : C ≃+* C, Extends g.val a := by
    obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hf.mem_powers_iff_mem_zpowers.mpr g.property)
    exact ⟨σ^i,hi ▸ h.pow i⟩
  choose a ha using hr
  obtain ⟨D,hd,hm⟩ := invariant_canonical G.subtype a ha Subtype.val_injective hL hl
  let t : G := ⟨τ,Subgroup.mem_zpowers _⟩
  rw [← hd]
  exact invariant_degree (ha t) D (hm t) hi

end AWC.Curve
