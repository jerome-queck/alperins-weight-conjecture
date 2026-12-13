module

public import AWC.CoordinateSystem

/-! # Bounding the degree left over after adjoining the labels -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField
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

end AWC.Curve
