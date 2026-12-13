module

public import AWC.SectionCut
public import AWC.UniquePlace

/-!
# A connectedness theorem for reduced section spaces

No compactness or discrete-value hypothesis is used here.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

variable [Fintype I] [Nonempty I] [FiniteDimensional K V]

theorem sliced (hw : Over v w) (ho : Surjective v) (hs : Spherical v) (n : ℕ)
    (W : Submodule K V) (hd : finrank K W ≤ n) (h : RestrictedSplit w W) :
    ∃ (label : Fin n → I) (f : Fin n → V →ₗ[K] K),
      (∀ a x, v (f a x) ≤ w (label a) x.val) ∧
      ∀ i (x : V), x ∈ W → Bounded w x.val → w i x.val = 1 →
        ∃ a, label a = i ∧ v (f a x) = 1 := by
  induction n generalizing W
  all_goals
    by_cases hn : W = ⊥
    · subst W
      refine ⟨fun _ => Classical.arbitrary _, fun _ => 0,
        fun a x => by simp, fun i x hx _ he => ?_⟩
      simp [show x = 0 from hx] at he
  · exact False.elim ((not_lt_of_ge hd) (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)))
  · rename_i n ih
    obtain ⟨i,x,hx,hi⟩ := h.pivot hw ho hn
    obtain ⟨f,hf,hl⟩ := (hw.gauge i V).detect hs x hi.1
    let b : Pivot v w W := ⟨hw,i,x,hx,hi,f,hf,hl⟩
    have hd' := Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt b.smaller).trans_le hd)
    obtain ⟨l,g,hg,hg'⟩ := ih b.nextSpace hd' (b.split h)
    refine ⟨Fin.cons b.i l, Fin.cons b.f g, ?_, ?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => exact b.le
      | succ a => exact hg a
    · intro j y hy hb he
      by_cases he' : b.i = j ∧ v (b.f y) = 1
      · exact ⟨0,he'⟩
      obtain ⟨hc,hu⟩ := b.transfer hb he he'
      obtain ⟨a,ha,ha'⟩ := hg' j (b.cut y) (b.cut_mem hy) (b.cut_bound hb) hu
      refine ⟨a.succ,ha,?_⟩
      change v (g a y) = 1
      apply equal_of_close ha'
      rw [Valuation.map_sub_swap, ← map_sub]
      exact (hg a _).trans_lt (by rw [ha]; exact hc)

theorem coordinates_of_split (hw : Over v w) (ho : Surjective v) (hs : Spherical v)
    (h : Splits w V) :
    ∃ label : Fin (finrank K V) → I, Nonempty (Coordinates v w V label) := by
  have ht : RestrictedSplit w (⊤ : Submodule K V) := by
    intro i x _ hx
    obtain ⟨y,hy⟩ := h i x hx
    exact ⟨y,mem_top,hy⟩
  obtain ⟨l,f,hf,hd⟩ := sliced hw ho hs (finrank K V) ⊤ (Submodule.finrank_le _) ht
  exact ⟨l,⟨hw,ho,LinearMap.pi f,hf,fun i x => hd i x mem_top⟩⟩

theorem unique_place (hw : Over v w) (ho : Surjective v) (hs : Spherical v)
    (hn : V ≠ ⊥) (h : Splits w V) (ht : ProductTest w V) : Subsingleton I := by
  obtain ⟨label,⟨C⟩⟩ := coordinates_of_split hw ho hs h
  let _ : Nonempty (Fin (finrank K V)) := ⟨⟨0,Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)⟩⟩
  exact C.unique (Fintype.card_fin _).symm ht

end AWC.Valued
