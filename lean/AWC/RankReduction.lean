module

public import AWC.Residues

/-!
# Reduction preserves linear dimension

For the needed inequality, cut off one coordinate at a time by a bounded
linear functional detecting the reduction of a unit vector.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

variable {k : Type*} [Field k] {X : Type*} [AddCommGroup X] [Module k X]
namespace ResidualMap
variable (R : ResidualMap v w k X) [Fintype I] [Nonempty I] [FiniteDimensional K V]

theorem rank_le (ho : Surjective v) (hs : Spherical v) (W : Submodule K V)
    [FiniteDimensional k (R.space W)] : finrank K W ≤ finrank k (R.space W) := by
  by_cases hn : W = ⊥
  · subst W
    rw [finrank_bot]
    exact Nat.zero_le _
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨i,y,hy,hb,he⟩ := unit_of_ne_zero R.over ho W x hx hne
  obtain ⟨f,hf,hl⟩ := (R.over.gauge i V).detect hs y he
  let U := W ⊓ LinearMap.ker f
  have hu : U ≤ W := inf_le_left
  have hr : R.space U < R.space W := by
    refine lt_of_le_not_ge (R.mono hu) fun h => ?_
    obtain ⟨z,hz,hz',he'⟩ := h (show R.map y.val ∈ R.space W from ⟨y,hy,hb,rfl⟩)
    have hc := (hl (y-z)).trans_lt (R.close hb hz' he'.symm i)
    rw [map_sub,hf,LinearMap.mem_ker.mp hz.2,sub_zero,map_one] at hc
    exact lt_irrefl _ hc
  let _ := Submodule.finiteDimensional_of_le hr.le
  have hlt : U < W := lt_of_le_of_ne hu (fun h => hr.ne (congrArg R.space h))
  have ih := rank_le ho hs U
  have hs' : U ⊔ K ∙ y = W := by
    refine le_antisymm (sup_le hu (span_le.mpr (Set.singleton_subset_iff.mpr hy))) fun z hz => ?_
    exact mem_sup.mpr ⟨z - f z • y,⟨W.sub_mem hz (W.smul_mem _ hy),
      LinearMap.mem_ker.mpr (by simp [hf])⟩,_, mem_span_singleton.mpr ⟨f z,rfl⟩,
      sub_add_cancel _ _⟩
  have hyn : y ≠ 0 := by intro h; simp [h] at hf
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ y)
  rw [hs',finrank_span_singleton hyn] at hd
  have := Submodule.finrank_lt_finrank_of_lt hr
  omega
termination_by finrank K W
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hlt

def Fits (V : Submodule K E) (Z : Submodule k X) : Prop :=
  ∀ x : V, Bounded w x.val → R.map x.val ∈ Z

def Full (V : Submodule K E) (Z : Submodule k X) : Prop :=
  ∀ z ∈ Z, ∃ x : V, Bounded w x.val ∧ R.map x.val = z

variable {R} {Z : Submodule k X} [FiniteDimensional k Z]

omit [Fintype I] [Nonempty I] [FiniteDimensional k Z] [FiniteDimensional K V] in
theorem Fits.le (h : R.Fits V Z) : R.space (⊤ : Submodule K V) ≤ Z := by
  rintro _ ⟨x,_,hb,rfl⟩
  exact h x hb

theorem Fits.dim (h : R.Fits V Z) (ho : Surjective v) (hs : Spherical v) :
    finrank K V ≤ finrank k Z := by
  let _ := Submodule.finiteDimensional_of_le h.le
  rw [← finrank_top K V]
  exact (R.rank_le ho hs ⊤).trans (Submodule.finrank_mono h.le)

theorem Fits.full (h : R.Fits V Z) (ho : Surjective v) (hs : Spherical v)
    (hd : finrank k Z ≤ finrank K V) : R.Full V Z := by
  let _ := Submodule.finiteDimensional_of_le h.le
  rw [← finrank_top K V] at hd
  have he := Submodule.eq_of_le_of_finrank_le h.le (hd.trans (R.rank_le ho hs ⊤))
  intro z hz
  rw [← he] at hz
  obtain ⟨x,_,hb,hx⟩ := hz
  exact ⟨x,hb,hx⟩

end ResidualMap
end AWC.Valued
