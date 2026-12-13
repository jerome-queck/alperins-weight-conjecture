module

public import AWC.FunctionDegree

/-!
# Extracting degrees from a subfield containing the powers

A purely inseparable overfield has no new separable elements. We use
this with two different choices of generators for a separating field.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
variable {K L : Type*} [Field K] [Field L]

variable {p s : ℕ}

theorem pure_of_powers [ExpChar L p] (D : Subfield L)
    (hd : ∀ x : L, x^(p^s) ∈ D) : IsPurelyInseparable D L := by
  let _ := (algebraMap D L).expChar (algebraMap D L).injective p
  exact (isPurelyInseparable_iff_pow_mem D p).mpr fun x => ⟨s,⟨_,hd x⟩,rfl⟩

theorem pure_fieldRange (L : Type*) [Field L] (p s : ℕ) [ExpChar L p] :
    IsPurelyInseparable (iterateFrobenius L p s).fieldRange L :=
  pure_of_powers (p := p) (s := s) _ (fun x => ⟨x,rfl⟩)

theorem separable_mem [Algebra K L] (D : Subfield L)
    [IsPurelyInseparable D L] (h : ∀ c : K, algebraMap K L c ∈ D)
    {x : L} (hx : IsSeparable K x) : x ∈ D := by
  let _ := ((algebraMap K L).codRestrict D h).toAlgebra
  let _ : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨c,hc⟩ := IsPurelyInseparable.inseparable D x (hx.tower_top D)
  exact hc ▸ c.property

theorem subfield_dvd [Algebra K L] (D : Subfield L)
    (h : ∀ c : K, algebraMap K L c ∈ D) : finrank D L ∣ finrank K L := by
  have hh : (algebraMap K L).fieldRange ≤ D := by
    rintro _ ⟨c,rfl⟩
    exact h c
  rw [← range_rank K L,← Subfield.relfinrank_mul_finrank_top hh]
  exact dvd_mul_left _ _

theorem separable_dvd [Algebra K L] {E : Type*} [Field E] [Algebra E L]
    (D : Subfield L) [IsPurelyInseparable D L]
    (h : ∀ c : K, algebraMap K L c ∈ D)
    (he : ∀ x : E, IsSeparable K (algebraMap E L x)) :
    finrank D L ∣ finrank E L :=
  subfield_dvd D (fun x => separable_mem D h (he x))

theorem power_inclusion (K L : Type*) [Field K] [Field L] [Algebra K L]
    (p s : ℕ) [ExpChar K p] [ExpChar L p]
    (x : (iterateFrobenius K p s).fieldRange) :
    algebraMap (iterateFrobenius K p s).fieldRange L x ∈ (iterateFrobenius L p s).fieldRange := by
  rw [IsScalarTower.algebraMap_apply (iterateFrobenius K p s).fieldRange K L]
  obtain ⟨_,c,rfl⟩ := x
  exact ⟨_,(RingHom.map_iterateFrobenius _ _ _ _).symm⟩

end AWC.Curve
