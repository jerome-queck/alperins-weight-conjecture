-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.MassChain
public import AWC.SphereSystems

/-! # Orienting the inertia generators -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked

/-! ## Reading inertia on each sheet -/

section
section
open Function AWC.Sheets.Two
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [CommRing R] {J H : Type*} [Group J] [Group H] {p : ℕ}
variable {ι : H →* J} {χ : J →* Side} {t : J} {w : R[G]}

variable (s : Two ι χ t)
include s

theorem weight_split (hw : Central w) (φ : H →* G) (c : G) {g : J} {a b : Prop}
    {x y : H} (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    weight w (.split a b) (s.induce φ c g) = value w a (φ x) * value w b (φ y) := by
  obtain ⟨-,hl,hr⟩ := s.split_coordinates φ c hx hy
  rw [weight,hl,hr]
  simpa using congrArg (fun r => value w a (φ x) * r) (value_conj hw b c⁻¹ (φ y))

theorem weight_ramified (φ : H →* G) (c : G) {g : J} {a : Prop} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    weight w (.ramified a) (s.induce φ c g) = value w a (φ x) := by
  have he := s.ramified_coordinate φ c hg hx
  rw [weight,he]

end

/-! ## Character eigenfunctions and orders of fixed elements -/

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

end

/-! ## Opposite orders at the two distinguished points -/

section
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

section
open TauCeti.AlgebraicGeometry
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V]
    {m r : ℕ} {g : Gal(V/F)} {P : Place C V} {z : C} {x : V}

theorem balance (hf : IsFunctionField C F) [IsAlgClosed C] {A B : Place C F} (hne : A ≠ B)
    {b : F} (hb : b ≠ 0) (h : ∀ W : Place C F, W ≠ A → W ≠ B → (m : ℤ) ∣ W.ord b) :
    (m : ℤ) ∣ A.ord b + B.ord b := by
  let t := Units.mk0 b hb
  let S := (Divisor.principal hf t).support
  let T := insert A (insert B S)
  have he : (∑ W ∈ S, W.ord b) = 0 := by
    have he := Divisor.degree_principal hf t
    rw [Divisor.degree_apply_of_isAlgClosed hf] at he
    exact (Finset.sum_congr rfl fun W _ => (Divisor.coeff_principal hf t W).symm).trans he
  have hh : S ⊆ T := fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hs : (∑ W ∈ T, W.ord b) = 0 := by
    rw [← he]
    symm
    refine Finset.sum_subset hh fun W _ hx => ?_
    exact of_not_not fun hn => hx (WeilDivisor.mem_support_iff.mpr
      ((Divisor.coeff_principal hf t W).symm ▸ hn))
  have ha : A ∈ T := Finset.mem_insert_self ..
  have hb' : B ∈ T.erase A := Finset.mem_erase.mpr ⟨hne.symm,
    Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  rw [← Finset.add_sum_erase _ _ ha,← Finset.add_sum_erase _ _ hb',← add_assoc] at hs
  rw [eq_neg_of_add_eq_zero_left hs,dvd_neg]
  refine Finset.dvd_sum fun W hw => ?_
  exact h W (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1

theorem fixed_at (hg : inertia F P = zpowers g) (hx : g x = x) :
    (Place.ramificationIdx F P : ℤ) ∣ P.ord x := by
  apply fixed_dvd
  have hh : inertia F P ≤ MulAction.stabilizer Gal(V/F) x := by
    rw [hg,zpowers_le]
    exact MulAction.mem_stabilizer_iff.mpr hx
  exact fun _ h => MulAction.mem_stabilizer_iff.mp (hh h)

omit [FiniteDimensional F V] in
theorem order_formula {b : F} (hb : algebraMap F V b = x^m) (W : Place C V) :
    (m : ℤ) * W.ord x = Place.ramificationIdx F W * (W.restrict C F).ord b := by
  rw [← Place.ord_pow,← hb,Place.ord_algebraMap_restrict C F]

omit [FiniteDimensional F V] in
theorem order_dvd {b : F} (hb : algebraMap F V b = x^m)
    (hd : (Place.ramificationIdx F P : ℤ) ∣ P.ord x) : (m : ℤ) ∣ (P.restrict C F).ord b := by
  obtain ⟨d,hd⟩ := hd
  refine ⟨d,mul_left_cancel₀ (show (Place.ramificationIdx F P : ℤ) ≠ 0 from
    Int.ofNat_ne_zero.mpr (Place.ramificationIdx_pos _ _).ne') ?_⟩
  rw [← order_formula hb,hd,mul_left_comm]

end

/-! ## Normalizing the action of an inertia generator -/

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

end

/-! ## The product relation synchronizes all inertia generators -/

open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V]
    {m r : ℕ} {g : Gal(V/F)} {P : Place C V} {z : C} {x : V}
variable {S : Finset (Place C F)} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    {i j : Fin r}

omit [Algebra C F] [Algebra C V] [IsScalarTower C F V] [FiniteDimensional F V]
    [IsGalois F V] in
theorem pair_character (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j)
    (ζ : rootsOfUnity m C) :
    ∃ χ : Gal(V/F) →* rootsOfUnity m C, χ (a i) = ζ ∧ χ (a j) = ζ⁻¹ ∧
      ∀ k, k ≠ i → k ≠ j → χ (a k) = 1 := by
  let u (k : Fin r) := (if k = i then ζ else 1) * (if k = j then ζ⁻¹ else 1)
  have hp : (List.ofFn u).prod = 1 := by
    rw [List.prod_ofFn]
    unfold u
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq',mul_inv_cancel]
  obtain ⟨χ,hχ⟩ := hr _ hp
  exact ⟨χ,by rw [hχ]; simp [u,h],by rw [hχ];simp [u,h.symm],
    fun k hk hl => by rw [hχ];simp [u,hk,hl]⟩

theorem off_pair (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hfix : ∀ k, k ≠ i → k ≠ j → a k x = x)
    {b : F} (hb : algebraMap F V b = x^m) (W : Place C F)
    (hi : W ≠ (v i).restrict C F) (hj : W ≠ (v j).restrict C F) :
    (m : ℤ) ∣ W.ord b := by
  by_cases hw : W ∈ points F v
  · obtain ⟨k,hk⟩ := mem_labels.mp hw
    have h : a k x = x := hfix k (by rintro rfl; exact hi hk.symm)
      (by rintro rfl;exact hj hk.symm)
    rw [← hk]
    exact order_dvd hb (fixed_at (hs.cyclic k) h)
  obtain ⟨P,rfl⟩ := Place.restrict_surjective (k:=C) (F:=F) (hf.finite_extension (E:=V)) W
  change (m : ℤ) ∣ (P.restrict C F).ord b
  apply order_dvd hb
  apply fixed_dvd
  intro g hg
  rw [hs.away P hw,Subgroup.mem_bot] at hg
  rw [hg]
  rfl

variable [IsAlgClosed C]

theorem tune_pair (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j) (ζ : rootsOfUnity m C) :
    ∃ c : ℤ, Tuned (v i) (a i) m (ζ.val : C) c ∧ Tuned (v j) (a j) m (ζ.val : C) c := by
  obtain ⟨χ,hi,hj,hk⟩ := pair_character hr h ζ
  obtain ⟨x,b,hx,hb,he⟩ := root_eigen χ
  have hn : b ≠ 0 := fun e => pow_ne_zero m hx (by rw [← hb,e,map_zero])
  have hfix (k : Fin r) (h1 : k ≠ i) (h2 : k ≠ j) : a k x = x := by
    rw [he,hk k h1 h2];simp
  have hd := balance hf (hs.distinct.ne h) hn (off_pair hf hs hfix hb)
  refine ⟨((v i).restrict C F).ord b,⟨x,hx,by rw [he,hi],order_formula hb _⟩,?_⟩
  apply Tuned.adjust (c := -((v j).restrict C F).ord b) _ (by rw [sub_neg_eq_add]; exact hd)
  refine ⟨x⁻¹,inv_ne_zero hx,?_,?_⟩
  · rw [map_inv₀,he,hj]
    change (algebraMap C V ((ζ.val⁻¹ : Cˣ) : C) * x)⁻¹ = _
    rw [Units.val_inv_eq_inv_val,map_inv₀,mul_inv_rev,inv_inv,mul_comm]
  rw [Place.ord_inv,mul_neg,order_formula hb,mul_neg]

theorem tune_all (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j) (ζ : rootsOfUnity m C) :
    ∃ c : ℤ, ∀ k, Tuned (v k) (a k) m (ζ.val : C) c := by
  obtain ⟨c,hc,_⟩ := tune_pair hf hs hr h ζ
  refine ⟨c,fun k => ?_⟩
  by_cases he : i = k
  · exact he ▸ hc
  obtain ⟨d,hd,ht⟩ := tune_pair hf hs hr he ζ
  exact ht.adjust (hc.congr hd (hs.cyclic i))

end AWC.Block.Marked
