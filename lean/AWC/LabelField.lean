-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.RationalDegree

/-!
# Extracting degrees from a subfield containing the powers

A purely inseparable overfield has no new separable elements. We use
this with two different choices of generators for a separating field.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField

section
section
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

end

/-! ## Columns for a separating coordinate -/

section
variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}

def localCoord (x : L) (c : I → S) (i : I) := x - algebraMap S L (c i)

theorem contains_coord [Nonempty I] (x : L) (c : I → S) :
    ∀ z : S⟮x⟯, algebraMap S⟮x⟯ L z ∈ (compositum S K (localCoord x c)).toSubfield := by
  let H := IntermediateField.adjoin K (Set.range (localCoord x c))
  let D := compositum S K (localCoord x c)
  have hc (a : S) : algebraMap S L a ∈ D.toSubfield :=
    IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩
  let i : I := Classical.arbitrary I
  have hu : localCoord x c i ∈ H := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
  have hx : x ∈ D := by
    have hv : localCoord x c i ∈ D := D.algebraMap_mem (⟨_,hu⟩ : H)
    simpa [localCoord] using D.add_mem hv (hc (c i))
  exact fun z => (adjoin_simple_le_iff (K := D.toSubfield.toIntermediateField hc)).mpr hx z.property

theorem comp_tower (K S : Type*) [Field K] [Field S] [Algebra K L] [Algebra S L]
    (u : I → L) : IsScalarTower K (compositum S K u) L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem coord_bound [Nonempty I] [FiniteDimensional E L] [IsPurelyInseparable K L]
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y)) :
    finrank (compositum S K (localCoord x c)) L ≤ finrank E L := by
  let D := compositum S K (localCoord x c)
  let _ := comp_tower K S (localCoord x c)
  let _ : IsPurelyInseparable D.toSubfield L := IsPurelyInseparable.tower_top K D L
  exact Nat.le_of_dvd finrank_pos (separable_dvd D.toSubfield (contains_coord (K := K) x c) hsep)

theorem coord_rank [Nonempty I] [FiniteDimensional E L] [ExpChar S p] [ExpChar L p]
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] (h : TauCeti.IsFunctionField S L)
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y))
    {b : ℕ} (hb : b * p^s =
      finrank (iterateFrobenius L p s).fieldRange
        (compositum S (iterateFrobenius L p s).fieldRange (localCoord x c))) :
    powerDegree S p s ≤ b * finrank E L := by
  let A := (iterateFrobenius L p s).fieldRange
  let D := compositum S A (localCoord x c)
  let _ := pure_fieldRange L p s
  let _ := comp_tower A S (localCoord x c)
  have he : p^s * powerDegree S p s = b * p^s * finrank D L := by
    rw [hb,← powerDegree_function h,finrank_mul_finrank]
    rfl
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (expChar_pos L p) s)
  rw [he, mul_comm b (p^s),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (coord_bound x c hsep))

end

/-! ## A simultaneous system of columns over the Frobenius subfield -/

variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}

structure CoordinateSystem (p s : ℕ) [ExpChar S p] [ExpChar L p] (x : L) (c : I → S)
    (J : Type*) where
  b : J → S
  independent : ∀ i, LinearIndependent (iterateFrobenius L p s).fieldRange
    (col (p^s) (algebraMap S L ∘ b) (localCoord x c i))
  change : ∀ i j, window (iterateFrobenius S p s).fieldRange (p^s)
      (algebraMap S L ∘ b) (localCoord x c i) ≤
    window (iterateFrobenius S p s).fieldRange (p^s) (algebraMap S L ∘ b) (localCoord x c j)

theorem coordinates [Fintype I] [Nonempty I] [FiniteDimensional E L] [ExpChar S p] [ExpChar L p]
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] (h : TauCeti.IsFunctionField S L)
    (x : L) (c : I → S) (hsep : ∀ y : E, IsSeparable S⟮x⟯ (algebraMap E L y))
    (hd : finrank (iterateFrobenius L p s).fieldRange
        (IntermediateField.adjoin (iterateFrobenius L p s).fieldRange (Set.range (localCoord x c))) =
      (p^s)^Fintype.card I) :
    ∃ m n : ℕ, Nonempty (CoordinateSystem p s x c (Fin m × Fin n)) ∧
      Nonempty (Fin m × Fin n) ∧ powerDegree S p s ≤ Fintype.card (Fin m × Fin n)*finrank E L := by
  let k := (iterateFrobenius S p s).fieldRange
  let A := (iterateFrobenius L p s).fieldRange
  let _ := ((algebraMap k L).codRestrict A (power_inclusion S L p s)).toAlgebra
  let _ : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ := powerDegree_pos h p s
  have he (i j : I) : localCoord x c i = localCoord x c j + algebraMap S L (c j - c i) := by
    rw [localCoord,localCoord,map_sub]; abel
  have hs (a : S) : ∃ z : k, algebraMap k S z = a ^ (p^s) :=
    ⟨(iterateFrobenius S p s).rangeRestrictField a,rfl⟩
  have hu (i : I) : ∃ z : A, algebraMap A L z = localCoord x c i ^ (p^s) :=
    ⟨(iterateFrobenius L p s).rangeRestrictField _,rfl⟩
  obtain ⟨m,n,b,hi,hc,hb⟩ :=
    independent_columns c _ he (pow_pos (expChar_pos S p) s).ne' hs hu hd
  have hr := coord_rank h x c hsep hb
  refine ⟨m,n,⟨⟨b,hi,hc⟩⟩,Fintype.card_pos_iff.mp ?_,hr⟩
  exact (Nat.pos_of_mul_pos_right (lt_of_lt_of_le
    (finrank_pos (R := k) (M := S)) hr))

end

/-! ## Bounding the degree left over after adjoining the labels -/

variable {K E S L I : Type*} [Field K] [Field E] [Field L] [Field S]
  [Algebra E L] [Algebra S L] [Algebra K L] {p s : ℕ}

def markedField (K : Type*) [Field K] [Algebra K L] (x : L) (c : I → S) :=
  IntermediateField.adjoin K (insert x (Set.range (algebraMap S L ∘ c)))

def shifts (p s : ℕ) [ExpChar L p] (x : L) (c : I → S) :=
  IntermediateField.adjoin (iterateFrobenius L p s).fieldRange (Set.range (localCoord x c))

theorem marked_contained [ExpChar L p] [ExpChar K p] [PerfectRing K p] (x : L) (c : I → S) :
    ∀ z : markedField K x c,
      algebraMap (markedField K x c) L z ∈ ((shifts p s x c)⟮x⟯).toSubfield := by
  let H := shifts p s x c
  let D := H⟮x⟯
  have hk (a : K) : algebraMap K L a ∈ D.toSubfield := by
    obtain ⟨b,hb⟩ := (surjective_frobenius K p).iterate s a
    have ha : algebraMap K L a ∈ H := by
      have he : iterateFrobenius K p s b = a := by rw [coe_iterateFrobenius]; exact hb
      rw [← he,RingHom.map_iterateFrobenius]
      exact H.algebraMap_mem ((iterateFrobenius L p s).rangeRestrictField _)
    exact D.algebraMap_mem (⟨_,ha⟩ : H)
  have hm : markedField K x c ≤ D.toSubfield.toIntermediateField hk := by
    apply adjoin_le_iff.mpr
    intro z hz
    change z ∈ D
    rcases hz with hz | ⟨i,hz⟩
    · rw [hz]; exact mem_adjoin_simple_self H x
    rw [← hz]
    have hu : localCoord x c i ∈ H := IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
    have hd : localCoord x c i ∈ D := D.algebraMap_mem (⟨_,hu⟩ : H)
    change algebraMap S L (c i) ∈ D
    simpa only [localCoord,sub_sub_cancel] using D.sub_mem (mem_adjoin_simple_self H x) hd
  exact fun z => hm z.property

theorem marked_remainder [hp : Fact p.Prime] [ExpChar L p] [ExpChar K p] [PerfectRing K p]
    [FiniteDimensional (iterateFrobenius L p s).fieldRange L] {h : ℕ} (x : L) (c : I → S)
    (hsep : ∀ y : E, IsSeparable (markedField K x c) (algebraMap E L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank E L → j ≤ h) :
    finrank (shifts p s x c) L ≤ (p^s) * p^h := by
  let H := shifts p s x c
  let D := H⟮x⟯
  have hq := (pow_pos hp.out.pos s).ne'
  have hx : finrank H D ≤ p^s := simple_step H hq
    ⟨(iterateFrobenius L p s).rangeRestrictField x,rfl⟩
  let hpure : IsPurelyInseparable D.toSubfield L :=
    pure_of_powers (p := p) (s := s) _ fun a => by
      have ha : a^(p^s) ∈ H := H.algebraMap_mem ((iterateFrobenius L p s).rangeRestrictField a)
      exact D.algebraMap_mem (⟨_,ha⟩ : H)
  let _ : IsPurelyInseparable D L := hpure
  have hdiv : finrank D L ∣ finrank E L :=
    separable_dvd D.toSubfield (marked_contained (p := p) (s := s) x c) hsep
  let _ := (algebraMap D L).expChar (algebraMap D L).injective p
  obtain ⟨j,hj⟩ := IsPurelyInseparable.finrank_eq_pow D L p
  rw [← finrank_mul_finrank H D L,hj]
  exact Nat.mul_le_mul hx (Nat.pow_le_pow_right hp.out.pos (hd j (hj ▸ hdiv)))

/-! ## The number of marks that must be omitted is uniformly bounded -/

variable [Fintype I] [hp : Fact p.Prime] [ExpChar L p] [ExpChar S p]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}

theorem select_labels (x : L) (c : I → S) (hf : TauCeti.IsFunctionField S L)
    (hs : powerDegree S p s = (p^s)^Fintype.card I)
    (hsep : ∀ y : E, IsSeparable (markedField K x c) (algebraMap E L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank E L → j ≤ h) :
    ∃ T : Finset I, Fintype.card I - T.card ≤ h ∧
      finrank (iterateFrobenius L p s).fieldRange (shifts p s x (fun i : T => c i.val)) =
        (p^s)^Fintype.card T := by
  let A := (iterateFrobenius L p s).fieldRange
  have hq := pow_pos hp.out.pos s
  let _ : FiniteDimensional (iterateFrobenius S p s).fieldRange S :=
    Module.finite_of_finrank_pos (show 0 < powerDegree S p s from hs.symm ▸ pow_pos hq _)
  let _ := powerDegree_pos hf p s
  let _ := pure_fieldRange L p s
  let _ := (algebraMap A L).expChar (algebraMap A L).injective p
  have hr := marked_remainder (s := s) x c hsep hd
  have hl : (p^s)^(Finset.univ : Finset I).card ≤ p^h * degree A (localCoord x c) (Finset.univ : Finset I) := by
    rw [Finset.card_univ,degree,layer,Finset.coe_univ,Set.image_univ]
    change _ ≤ p^h * finrank A (shifts p s x c)
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [← hs,← powerDegree_function hf]
    change finrank A L ≤ _
    rw [← finrank_mul_finrank A (shifts p s x c) L, ← mul_assoc, mul_comm (p^s*p^h)]
    exact Nat.mul_le_mul_left _ hr
  have hu (i : I) : ∃ z : A, algebraMap A L z = localCoord x c i ^ (p^s) :=
    ⟨(iterateFrobenius L p s).rangeRestrictField _,rfl⟩
  obtain ⟨T,_,he,ht⟩ := select (localCoord x c) Finset.univ hu hl
  rw [Finset.card_univ] at ht
  refine ⟨T,ht,?_⟩
  rw [degree,layer, ← Set.range_domRestrict] at he
  rw [Fintype.card_coe]
  exact he

end AWC.Curve
