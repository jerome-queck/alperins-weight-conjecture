module

public import AWC.HyperResidue
public import AWC.SphereFinite

/-! # A maximal intermediate field with prescribed residue is spherical -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function IntermediateField
variable {K L Γ T : Type*} [Field K] [Field L] [Field T] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {s : Reduction w T} {H : Subfield T}


theorem Approx.unitTimes {z : L} {b : K} (h : Approx w z (algebraMap K L b))
    (s : Reduction w T) (H : Subfield T) : UnitTimes K s H z := by
  have e := (Approx.refl (v := w) h.left).div h
  rw [div_self h.left] at e
  have hu : w (z / algebraMap K L b) = 1 := by
    rw [map_div₀,h.value,div_self h.pos.ne']
  refine ⟨b,_,hu,?_,(mul_div_cancel₀ _ h.right).symm⟩
  have he : s.red (z / algebraMap K L b) = s.red 1 :=
    (s.eq hu.le (map_one w).le).mpr (e.trans_eq (map_one w))
  rw [he,s.one]
  exact H.one_mem

theorem admissible_meets [IsAlgClosed L] {M : IntermediateField K L}
    (hM : Maximal (Admissible s H) M) {I : Type*} [Nonempty I] {a : I → M} {r : I → Γ}
    (h : ∃ x, Inside w a r x) : ∃ x : M, Inside w a r x.val := by
  obtain ⟨y,hy,ht⟩ := immediate_point h
  let N := M⟮y⟯.restrictScalars K
  have hn : Admissible s H N := by
    intro z hz
    by_cases h₀ : z = 0
    · simpa [h₀] using UnitTimes.base s H (0:K)
    obtain ⟨b,hb⟩ := ht z hz h₀
    exact hM.prop.trans (hb.unitTimes (b := b) s H)
  have hle : N ≤ M := hM.le_of_ge hn fun z hz =>
    M⟮y⟯.algebraMap_mem (⟨z,hz⟩ : M)
  exact ⟨⟨y,hle (mem_adjoin_simple_self M y)⟩,hy⟩

namespace Hyper
open Filter
omit [Algebra K L] in
theorem prescribed_spherical [Algebra K (Hyper L)] [IsAlgClosed L] [Countable Γ]
    {v : Valuation L Γ} {M : IntermediateField K (Hyper L)}
    {s : Reduction (val v) T} (hM : Maximal (Admissible s H) M) {t : Valuation M Γ}
    (ht : ∀ x : M, Germ.const (t x) = val v x.val) :
    Spherical t := by
  apply spherical_countable
  intro I hn a r h
  have he (i j : I) : val v ((a i).val - (a j).val) ≤
        max (Germ.const (r i)) (Germ.const (r j)) := by
    rw [← Germ.const_max]
    exact (ht (a i-a j)).symm.trans_le (Germ.const_le (h i j))
  obtain ⟨x,hx⟩ := intersect v (fun i => (a i).val) (fun i => Germ.const (r i)) he
  obtain ⟨y,hy⟩ := admissible_meets hM (a := a) (r := fun i => Germ.const (r i)) ⟨x,hx⟩
  refine ⟨y,fun i => ?_⟩
  rw [← Germ.const_le_iff (l := U),ht]
  exact hy i

end Hyper
end AWC.Valued
