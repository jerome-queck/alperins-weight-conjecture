module

public import Block.Orientation

/-! # Transferring normalized generators through the double cover -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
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

end AWC.Block.Marked
