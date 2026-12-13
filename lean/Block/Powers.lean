module

public import Block.Response

/-! # Uniqueness of a normalized generator in finite images -/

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
variable {c : ℤ}

omit [FiniteDimensional F V] [IsGalois F V] in
theorem Tuned.power (h : Tuned P g m z c) (k : ℕ) : Tuned P (g^k) m (z^k) c := by
  obtain ⟨y,hy,he,ho⟩ := h
  refine ⟨y,hy,?_,ho⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,
      show g (algebraMap C V (z^k)) = _ from (g.restrictScalars C).commutes _,he,
      pow_succ,map_mul,mul_assoc]

theorem equal_pow {G : Type*} [Group G] {u : G} {i : ℕ} (hz : orderOf z = m) (hm : 0 < m)
    (hd : orderOf u ∣ m) (h : z^i = z) : u^i = u := by
  have hn : z ≠ 0 := fun he => by rw [he,orderOf_zero] at hz;omega
  let a := Units.mk0 z hn
  have hq : a^i = a^1 := Units.ext (by rw [Units.val_pow_eq_pow_val,pow_one];exact h)
  have ha : orderOf a = m := orderOf_units.symm.trans hz
  have hu := (pow_eq_pow_iff_modEq.mp hq).of_dvd (show orderOf u ∣ orderOf a by rwa [ha])
  exact (pow_eq_pow_iff_modEq.mpr hu).trans (pow_one _)

variable {L : Type} [Field L] [Algebra C L] [Algebra F L] [Algebra L V]
    [IsScalarTower C F L] [IsScalarTower C L V] [IsScalarTower F L V]
    [FiniteDimensional F L] [FiniteDimensional L V] [IsGalois F L]

omit [Algebra C F] [IsScalarTower C F V] [FiniteDimensional F V] [IsGalois F V]
    [IsScalarTower C F L] [FiniteDimensional F L] in
theorem Tuned.up (h : Tuned (P.restrict C L) (res F L V g) m z c) :
    Tuned P g m z c := by
  obtain ⟨y,hy,he,ho⟩ := h
  refine ⟨algebraMap L V y,(map_ne_zero _).mpr hy,?_,?_⟩
  · rw [← g.restrictNormal_commutes L]
    change algebraMap L V (res F L V g y) = _
    rw [he,map_mul,← IsScalarTower.algebraMap_apply C L V]
  rw [Place.ord_algebraMap_restrict C L,
    Place.ramificationIdx_restrict_mul (F₀:=F) (F₁:=L) (k₁:=C),Nat.cast_mul,
    mul_left_comm,ho,mul_assoc]

variable {G : Type*} [Group G] [CharZero C]

theorem identify (hg : g ∈ inertia F P) {x : Gal(L/F)}
    (hi : inertia F (P.restrict C L) = zpowers x)
    (ht : Tuned (P.restrict C L) x m z c) (hr : Response P g m z c)
    (hz : orderOf z = m) (hm : 0 < m) (hd : Nat.card G ∣ m)
    (φ : Gal(L/F) →* G) : φ (res F L V g) = φ x := by
  let _ := IsGalois.tower_top_of_isGalois F L V
  have hl : res F L V g ∈ zpowers x := by
    rw [← hi,← res_inertia]
    exact ⟨_,hg,rfl⟩
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hl)
  have h := ht.power k
  rw [hk] at h
  have he := h.up.response.unique hr hg hm.ne'
  rw [← hk,map_pow]
  exact equal_pow hz hm ((_root_.orderOf_dvd_natCard _).trans hd) he

end AWC.Block.Marked
