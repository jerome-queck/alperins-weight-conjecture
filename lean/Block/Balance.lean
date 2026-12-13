module

public import Block.Eigenfunction

/-! # Opposite orders at the two distinguished points -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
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

end AWC.Block.Marked
