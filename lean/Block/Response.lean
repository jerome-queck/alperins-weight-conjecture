-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Orientation

/-! # Transferring normalized generators through the double cover -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

section
section
open AWC.Sheets AWC.Sheets.Side
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

variable {m : ℕ} {z : C} {c : ℤ} {x : Gal(V/E)}

omit [IsScalarTower C F E] [FiniteDimensional F E] [IsAlgClosed C] in
theorem plain_tuned (hi : inertia F W = zpowers g) (ht : Tuned W g (2*m) z c)
    (hx : forget F E V x = g) : Tuned W x m (z^2) c := by
  have he : Place.ramificationIdx F W = Place.ramificationIdx E W := by
    rw [← inertia_card,← inertia_card,hi,inertia_plain hi hx,Nat.card_zpowers,
      Nat.card_zpowers,← hx,orderOf_injective _ forget_inj]
  obtain ⟨y,hy,hy',ho⟩ := ht
  refine ⟨y^2,pow_ne_zero _ hy,?_,?_⟩
  · rw [← hx] at hy'
    change x y = _ at hy'
    rw [map_pow,hy',map_pow,mul_pow]
  rw [he, Nat.cast_mul,Nat.cast_ofNat] at ho
  rw [W.ord_pow,Nat.cast_ofNat,← ho]
  ring

omit [IsScalarTower C F E] [FiniteDimensional F E] [IsAlgClosed C] in
theorem cross_tuned (s : Two (forget F E V) χ t) (hi : inertia F W = zpowers g)
    (ht : Tuned W g (2*m) z c) (hg : χ g = cross) (hx : forget F E V x = g^2) :
    Tuned W x m (z^2) c := by
  have hd := orderOf_map_dvd χ g
  rw [hg,show orderOf cross = 2 from orderOf_eq_prime (by rw [sq]; rfl) (by decide)] at hd
  have he : Place.ramificationIdx F W = 2 * Place.ramificationIdx E W := by
    rw [← inertia_card,← inertia_card,hi,inertia_cross s hi hg hx,Nat.card_zpowers,
      Nat.card_zpowers,← orderOf_injective (forget F E V) forget_inj x,hx,
      orderOf_pow_of_dvd (by decide) hd,Nat.mul_div_cancel' hd]
  obtain ⟨y,hy,hy',ho⟩ := ht
  refine ⟨y,hy,?_,?_⟩
  · change forget F E V x y = _
    rw [hx,pow_two,AlgEquiv.mul_apply,hy',map_mul,
      show g (algebraMap C V z) = _ from (g.restrictScalars C).commutes z,
      hy',map_pow,pow_two,mul_assoc]
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_assoc] at ho
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) ho

omit [IsScalarTower C F E] [FiniteDimensional F E] [IsAlgClosed C] in
theorem lift_tuned (s : Two (forget F E V) χ t) (hi : inertia F W = zpowers g)
    (ht : Tuned W g (2*m) z c) :
    ∃ x : Gal(V/E), inertia E W = zpowers x ∧ Tuned W x m (z^2) c := by
  cases hg : χ g
  · obtain ⟨y,hy⟩ := (s.even g).mp hg
    exact ⟨y,inertia_plain hi hy,plain_tuned hi ht hy⟩
  obtain ⟨y,hy⟩ := (s.even (g^2)).mp (by rw [map_pow,hg,sq];rfl)
  exact ⟨y,inertia_cross s hi hg hy,cross_tuned s hi ht hg hy⟩

theorem tuned_over (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hs : SphereData (Arithmetic.project F D) v a) (ht : ∀ i, Tuned (v i) (a i) (2*m) z c)
    (hW : W.restrict C E ∈ D) :
    ∃ x : Gal(V/E), inertia E W = zpowers x ∧ Tuned W x m (z^2) c := by
  have h := hs.contains (project_mem hW)
  rw [Place.restrict_restrict] at h
  obtain ⟨i,hi⟩ := mem_labels.mp h
  obtain ⟨f,rfl⟩ := Place.exists_smul_eq_of_restrict_eq hi
  apply lift_tuned s _ ((ht i).move f)
  rw [inertia_smul hv,hs.cyclic,mapped_zpowers]
  rfl

end

/-! ## The residue of the ratio along inertia -/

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

end

/-! ## Uniqueness of a normalized generator in finite images -/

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
