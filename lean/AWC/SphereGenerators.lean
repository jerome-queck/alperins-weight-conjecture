module

public import AWC.AdjacentStrips
public import AWC.OuterStrips
public import AWC.SphereComparison

/-! # A generating tuple of cyclic inertia groups on the complex sphere -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

def q : Fin (n+1) → Option ℂ := Fin.snoc (α:=fun _ => Option ℂ) (some ∘ L.c) none

@[simp] theorem q_cast (j : Fin n) : L.q j.castSucc = some (L.c j) := Fin.snoc_castSucc _ _ _
@[simp] theorem infinity : L.q (Fin.last n) = none := Fin.snoc_last _ _

theorem distinct : Injective L.q := by
  intro i k
  cases i using Fin.lastCases <;> cases k using Fin.lastCases <;> simp [L.inj.eq_iff]

theorem q_range : some z ∈ range L.q ↔ z ∈ range L.c := by
  constructor
  · rintro ⟨i,hi⟩
    cases i using Fin.lastCases
    · simp at hi
    · rename_i j
      rw [q_cast] at hi
      exact ⟨j,Option.some.inj hi⟩
  rintro ⟨j,rfl⟩
  exact ⟨_,L.q_cast j⟩

def atlas : Atlas n where
  q := L.q
  U := L.U
  D := L.D
  strip := L.strip
  distinct := L.distinct
  infinity := L.infinity
  openU := L.openU
  openD := L.openD
  plane _ := L.union.trans (not_congr L.q_range.symm)
  overlap _ := L.overlap
  conU j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.inf_con
    exact L.finite_con _
  conD j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.flip.inf_con
    exact L.flip.finite_con _
  left j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast]
    · exact L.inf_left
    exact L.finite_left _
  right j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast,advance_last,advance_cast]
    · exact L.inf_right
    exact L.finite_right _
  near j := by
    cases j using Fin.lastCases <;> simp only [infinity,q_cast,advance_last,advance_cast]
    · exact L.inf_near
    exact L.finite_near _
  scU := L.scU
  scD := L.scD
  openStrip := L.open_strip
  connectedStrip := L.con_strip
  unique := L.unique

end Layout

theorem atlases : HasAtlases := by
  intro T ht
  obtain ⟨n,L,rfl⟩ := layout_exists T ht
  exact ⟨n,L.atlas,fun _ hz => L.q_range.mpr hz⟩

theorem systems : Arithmetic.Systems ℂ Base := atlases.systems

end AWC.Sphere

namespace AWC
universe u

theorem alperin_of_existence (hl : SphereExistence) : AlperinWeight.{u} :=
  alperin_of_sphere Sphere.systems hl

end AWC
