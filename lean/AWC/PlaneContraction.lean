module

public import AWC.AnalyticRoot

/-! # Contracting a plane domain first vertically and then horizontally -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}

theorem contract_level (p : ℂ ≃ₜ ℝ × ℝ) (U : Set ℂ) (x y : ℝ)
    (h : p.symm (x,y) ∈ U)
    (hv : ∀ z ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      p.symm ((p z).1,a*(p z).2+b*y) ∈ U)
    (hh : ∀ z ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      p.symm (a*(p z).1+b*x,y) ∈ U) :
    ContractibleSpace U := by
  let m : C(U,U) := ⟨fun z => ⟨p.symm ((p z).1,y),by
    simpa using hv _ z.property 0 1 le_rfl zero_le_one (zero_add _)⟩,by fun_prop⟩
  let c : U := ⟨p.symm (x,y),h⟩
  apply (contractible_iff_id_nullhomotopic U).mpr
  refine ⟨c,ContinuousMap.Homotopic.trans (g:=m) ?_ ?_⟩
  · refine ⟨⟨⟨fun t => ⟨p.symm ((p t.2).1,(1-t.1.val)*(p t.2).2+t.1.val*y),
        hv _ t.2.property _ _ (sub_nonneg.mpr t.1.property.2) t.1.property.1
          (sub_add_cancel ..)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      simp
    · intro z
      apply Subtype.ext
      simp [m]
  · refine ⟨⟨⟨fun t => ⟨p.symm ((1-t.1.val)*(p t.2).1+t.1.val*x,y),
        hh _ t.2.property _ _ (sub_nonneg.mpr t.1.property.2) t.1.property.1
          (sub_add_cancel ..)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      simp [m]
    · intro z
      apply Subtype.ext
      simp [c]

theorem blend_gt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : r < u) (hv : r < v) : r < a*u+b*v := by
  have he' := congrArg (· * r) he
  rcases ha.eq_or_lt with h|h
  · subst a; simp at he; simpa [he] using hv
  nlinarith [mul_lt_mul_of_pos_left hu h,mul_le_mul_of_nonneg_left hv.le hb]

theorem blend_lt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : u < r) (hv : v < r) : a*u+b*v < r := by
  simpa only [mul_neg,← neg_add,neg_lt_neg_iff] using
    blend_gt ha hb he (neg_lt_neg hu) (neg_lt_neg hv)

end AWC.Sphere
