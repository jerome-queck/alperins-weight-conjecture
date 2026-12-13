module

public import AWC.SphereResidue

/-! # Uniqueness and the degree formula for extensions of a spherical field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Submodule
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}

variable {I : Type*} [Fintype I]

theorem top_splits {t : I → Valuation L Γ} (h : Over v t) (ho : Surjective v)
    (hi : Injective t) : Splits t (⊤ : Submodule K L) := by
  intro i x hx
  obtain ⟨b,_,hb,hb'⟩ := separate h ho hi i Finset.univ
  have hn : b ≠ 0 := (t i).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have hc : t i (x.val / b) ≤ 1 := by rw [map_div₀,hb,div_one]; exact hx i
  obtain ⟨z,hz,he,_⟩ := bounded_lift h ho (x.val / b)
  refine ⟨⟨z*b,mem_top⟩,?_,fun j hj => ?_⟩
  · have he' := he i hc
    rw [show x.val/b-z = (x.val-z*b)/b from by rw [sub_div, mul_div_cancel_right₀ _ hn],
      map_div₀,hb,div_one] at he'
    exact he'
  · change t j (z*b) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hz _)).trans_lt (hb' j (Finset.mem_univ _) hj.symm)

variable [FiniteDimensional K L]

theorem unique_extension {t : Valuation L Γ} (hs : Spherical v) (ho : Surjective v)
    (hw : ∀ a, w (algebraMap K L a) = v a) (ht : ∀ a, t (algebraMap K L a) = v a) :
    w = t := by
  classical
  by_contra hn
  let f : Bool → Valuation L Γ := fun b => if b then w else t
  have hf : Over v f := fun b => by cases b; exact ht; exact hw
  have hi : Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f,hn,Ne.symm hn]
  have hp : ProductTest f (⊤ : Submodule K L) := by
    intro i x hx _
    obtain ⟨z,hz,he,_⟩ := bounded_lift hf ho x.val
    exact ⟨⟨z,mem_top⟩,hz,he i hx.le⟩
  have hsub := unique_place hf ho hs top_ne_bot (top_splits hf ho hi) hp
  exact Bool.false_ne_true (hsub.elim _ _)

variable {k l : Type*} [Field k] [Field l] [Algebra k l]
    {r : Reduction v k} {s : Reduction w l}

def Prolongation.sole (P : Prolongation r s) :
    Places v (fun _ : Unit => w) k (fun _ => l) :=
  ⟨fun _ => P.over,r,fun _ => s,fun a ha _ => P.restrict a ha⟩

theorem Prolongation.finite (P : Prolongation r s) (ho : Surjective v) :
    FiniteDimensional k l :=
  P.sole.finite ho (fun _ _ _ => Subsingleton.elim _ _)

theorem Prolongation.degree (P : Prolongation r s) (hs : Spherical v) (ho : Surjective v) :
    finrank k l = finrank K L := by
  let _ := P.finite ho
  have h : P.sole.InSpace (⊤ : Submodule K L) (fun _ => ⊤) := fun _ _ _ => mem_top
  apply le_antisymm
  · simpa using P.sole.sum_le ho (fun _ _ _ => Subsingleton.elim _ _)
  · simpa using h.comparison ho hs

end AWC.Valued
