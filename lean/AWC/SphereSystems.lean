-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SphereRecords
public import AWC.SheetBounds
public import AWC.ComplexComparison

/-! # Bounding counts above and below using covers of the sphere -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra F E] [IsScalarTower C F E] [FiniteDimensional F E]
    [IsAlgClosed C] [CharZero C] [IsGalois F E]

section
variable {G : Type*} [Group G] [Finite G] {D : Finset (Place C E)}

/-- The generators part of the theorem over a punctured sphere. -/
def Systems (C F : Type) [Field C] [Field F] [Algebra C F] : Prop :=
  ∀ (V : Type) [Field V] [Algebra F V] [Algebra C V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V] (S : Finset (Place C F)),
    ∃ (r : ℕ) (v : Fin r → Place C V) (a : Fin r → Gal(V/F)), SphereData S v a

/-- A sufficiently large cover of the sphere containing the double cover. -/
def Saturated (F : Type) [Field F] [Algebra C F] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E] (D : Finset (Place C E)) (W : Type*) [Group W] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra E L) (_ : Algebra C L)
    (_ : IsScalarTower F E L) (_ : IsScalarTower C E L) (_ : IsScalarTower C F L)
    (_ : FiniteDimensional F L) (_ : FiniteDimensional E L) (_ : IsGalois F L) (_ : IsGalois E L)
    (r : ℕ) (v : Fin r → Place C L) (a : Fin r → Gal(L/F)),
    SphereData (project F D) v a ∧ Realizes a W

attribute [local instance 2000] Algebra.toSMul

theorem Systems.upper (P : ℕ → Prop) (h : Systems C F) (d : DoubleCover C F E)
    (V : Type) [Field V] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] [IsGalois E V] :
    Nat.card (MapsWith P D V G) ≤ labelCount (fun x : G => P (orderOf x)) D.card := by
  let _ := ((algebraMap E V).comp (algebraMap F E)).toAlgebra
  let _ : IsScalarTower F E V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ C F E V
  let _ := Algebra.charZero_of_charZero C F
  let _ := FiniteDimensional.trans F E V
  let Ω := AlgebraicClosure V
  let _ := ((algebraMap V Ω).comp (algebraMap F V)).toAlgebra
  let _ : IsScalarTower F V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans F V Ω⟩
  let M := normalClosure F V Ω
  let _ := ((algebraMap V M).comp (algebraMap E V)).toAlgebra
  let _ : IsScalarTower E V M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ F E V M
  let _ := ((algebraMap V M).comp (algebraMap C V)).toAlgebra
  let _ : IsScalarTower C V M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := IsScalarTower.to₁₂₄ C E V M
  let _ := IsScalarTower.to₁₂₄ C F V M
  let _ : IsGalois F M := ⟨⟩
  let _ := IsGalois.tower_top_of_isGalois F E M
  let _ := IsGalois.tower_top_of_isGalois F V M
  let _ := FiniteDimensional.right F E M
  let _ := FiniteDimensional.right F V M
  obtain ⟨_,_,_,hm⟩ := h M (project F D)
  exact (maps_mono (V:=M) P D).trans (hm.upper P d)

variable {L : Type} [Field L] [Algebra C L] [Algebra E L] [Algebra F L]
    [IsScalarTower C E L] [IsScalarTower C F L] [IsScalarTower F E L] [FiniteDimensional F L]
    [FiniteDimensional E L] [IsGalois F L] [IsGalois E L]
    {r : ℕ} {v : Fin r → Place C L} {a : Fin r → Gal(L/F)}

/-- Realizing all assignments for one order condition gives equality.
The same system works for *every* order condition P. -/
theorem Systems.saturation (P : ℕ → Prop) (h : Systems C F) (d : DoubleCover C F E)
    (ha : SphereData (project F D) v a) (hf : Realizes a (Double G))
    (V : Type) [Field V] [Algebra C V] [Algebra E V] [IsScalarTower C E V]
    [FiniteDimensional E V] [IsGalois E V] [Algebra L V] [IsScalarTower E L V] :
    let _ := IsScalarTower.to₁₃₄ C E L V
    let _ := FiniteDimensional.right E L V
    let _ := IsGalois.tower_top_of_isGalois E L V
    Bijective (inflateOrders (P:=P) (G:=G) (T:=D) (E:=L) (V:=V)) := by
  let _ := IsScalarTower.to₁₃₄ C E L V
  let _ := FiniteDimensional.right E L V
  let _ := IsGalois.tower_top_of_isGalois E L V
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inflateOrders_inj P D,?_⟩
  apply le_antisymm (maps_mono P D)
  rw [ha.count P d hf]
  exact h.upper P d V

end

/-! ## Stability and surjectivity from a single sufficiently large Galois cover -/

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {D : Finset (Place C E)}

omit [Finite G] in
/-- The generating-tuple count uses precisely the nonidentity p-elements. -/
theorem power_labels (n : ℕ) :
    labelCount (fun x : G => powerOrder p (orderOf x)) n = allCount p n G := by
  have h : (fun x : G => powerOrder p (orderOf x)) = fun x => PElem p x ∧ x ≠ 1 := by
    funext a
    apply propext
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨⟨_,orderOf_dvd_iff_pow_eq_one.mp hi.dvd⟩,fun ha => ?_⟩
      rw [ha,orderOf_one] at hi
      exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero i)).ne hi
    rintro ⟨⟨n,hn⟩,ha⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr hn)
    cases i with
    | zero => exact (ha (orderOf_eq_one_iff.mp (hi.trans (pow_zero _)))).elim
    | succ i => exact ⟨i,hi⟩
  rw [h]
  rfl

theorem Saturated.stable (h : Systems C F) (d : DoubleCover C F E)
    (hs : Saturated F D (Double G)) :
    StableCount p G D (generatingCount p D.card G) := by
  obtain ⟨L,_,_,_,_,_,_,_,_,_,_,_,r,v,a,ha,hf⟩ := hs
  refine ⟨L,inferInstance,inferInstance,inferInstance,?_⟩
  intro V _ _ _ _ _ _ _ _
  let _ := IsScalarTower.to₁₃₄ C E L V
  let _ := FiniteDimensional.right E L V
  let _ := IsGalois.tower_top_of_isGalois E L V
  have hh (H : Subgroup G) : Nat.card (Maps p D V H) = allCount p D.card H := by
    let P := powerOrder p
    have hr := hf.subgroup ha.toLoops H
    have hb := h.saturation P d ha hr V
    exact (Nat.card_congr (Equiv.ofBijective _ hb).symm).trans
      ((ha.count P d hr).trans (power_labels D.card))
  apply Nat.cast_injective (R:=ℤ)
  rw [← sieve_covers,← sieve_tuples]
  exact congrArg sieve (funext fun H => congrArg Nat.cast (hh H))

end AWC.Arithmetic
