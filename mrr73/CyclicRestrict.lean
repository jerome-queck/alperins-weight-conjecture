import CyclicConj
import Mathlib.GroupTheory.GroupAction.Quotient

noncomputable section

namespace AWC.Cyclic.Over

universe u v
variable {G H A : Type u} [Group G] [Group H] [Group A]
variable (e : Over G H A) (D : Subgroup A)

/-- Restrict the ambient group to the inverse image of a subgroup of the acting group. -/
def restrict : Over G (D.comap e.proj) A where
  inc := e.inc.codRestrict (D.comap e.proj) fun g => by
    change e.proj (e.inc g) ∈ D
    rw [e.zero]
    exact D.one_mem
  inj := fun _ _ h => e.inj (congrArg Subtype.val h)
  proj := e.proj.comp (D.comap e.proj).subtype
  exact := by
    ext h
    constructor
    · rintro ⟨g, rfl⟩
      exact e.zero g
    · intro hh
      have hh' : h.val ∈ e.inc.range := by
        rw [e.exact]
        exact hh
      obtain ⟨g, hg⟩ := hh'
      exact ⟨g, Subtype.ext hg⟩

@[simp]
theorem restrict_inc_coe (g : G) : ((e.restrict D).inc g : H) = e.inc g := rfl

@[simp]
theorem restrict_proj (h : D.comap e.proj) : (e.restrict D).proj h = e.proj h.val := rfl

@[simp]
theorem restrict_conj (h : D.comap e.proj) : (e.restrict D).conj h = e.conj h.val := by
  ext g
  apply e.inj
  have hh := congrArg Subtype.val ((e.restrict D).conj_spec h g)
  exact hh.trans (e.conj_spec h.val g).symm

theorem restrict_stabilizer_map {X : Type v} [MulAction H X] (x : X) :
    (MulAction.stabilizer (D.comap e.proj) x).map (e.restrict D).proj =
      ((MulAction.stabilizer H x).map e.proj) ⊓ D := by
  ext a
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h.val, hh, rfl⟩, h.property⟩
  · rintro ⟨⟨h, hh, rfl⟩, hD⟩
    exact ⟨⟨h, hD⟩, hh, rfl⟩

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.restrict_conj
#print axioms AWC.Cyclic.Over.restrict_stabilizer_map
