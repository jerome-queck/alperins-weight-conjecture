module

public import AWC.PrescribedSphere

/-! # Pulling back a residue presentation along field embeddings -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function IntermediateField
variable {K L Γ T : Type*} [Field K] [Field L] [Field T] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {s : Reduction w T} {H : Subfield T}

variable {S Δ : Type*} [Field S] [LinearOrderedCommGroupWithZero Δ] {v : Valuation K Δ}

theorem Reduction.pullback (s : Reduction w T) (f : S →+* T)
    (h : ∀ x, v x ≤ 1 ↔ w (algebraMap K L x) ≤ 1)
    (h' : ∀ x, v x < 1 ↔ w (algebraMap K L x) < 1)
    (hi : ∀ x, v x ≤ 1 → s.red (algebraMap K L x) ∈ f.fieldRange)
    (ho : ∀ b : S, ∃ x, v x ≤ 1 ∧ s.red (algebraMap K L x) = f b) :
    ∃ r : Reduction v S, ∀ x, v x ≤ 1 → f (r.red x) = s.red (algebraMap K L x) := by
  choose! a ha using (show ∀ x, v x ≤ 1 → ∃ y, f y = s.red (algebraMap K L x) from hi)
  refine ⟨⟨a,fun {x y} hx hy => f.injective ?_,fun {x y} hx hy => f.injective ?_,
    fun {x} hx => ?_,f.injective ?_,fun b => ?_⟩,ha⟩
  · rw [ha _ (v.map_add_le hx hy),map_add,map_add,ha _ hx,ha _ hy,s.add ((h _).mp hx) ((h _).mp hy)]
  · have he : v (x*y) ≤ 1 := by
      rw [map_mul];exact (mul_le_mul_of_nonneg_right hx zero_le).trans (by rwa [one_mul])
    rw [ha _ he,map_mul,map_mul,ha _ hx,ha _ hy,s.mul ((h _).mp hx) ((h _).mp hy)]
  · rw [← map_eq_zero_iff f f.injective,ha _ hx,s.zero ((h _).mp hx),h']
  · rw [ha _ (map_one v).le,map_one,s.one,map_one]
  · obtain ⟨x,hx,he⟩ := ho b
    exact ⟨x,hx,f.injective ((ha x hx).trans he)⟩

end AWC.Valued
