module

public import AWC.SphereUnique

/-! # Spherical completeness passes to finite extensions -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Submodule
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}


theorem Coordinates.bound {V : Submodule K L} {A : Type*} {label : A → Unit}
    (C : Coordinates v (fun _ : Unit => w) V label) (x : V) (r : Γ)
    (h : ∀ a, v (C.f x a) ≤ r) : w x.val ≤ r := by
  by_cases hn : r = 0
  · have hx : C.f x = 0 := funext fun a => v.zero_iff.mp
      (le_antisymm ((h a).trans_eq hn) zero_le)
    rw [C.injective (hx.trans (map_zero C.f).symm),coe_zero,map_zero]
    exact zero_le
  obtain ⟨c,hc⟩ := C.onto r
  have hh (a) : v (C.f (c⁻¹ • x) a) ≤ 1 := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,hc,inv_mul_le_iff₀
      (pos_of_ne_zero hn),mul_one]
    exact h _
  have ht := C.of_low _ hh ()
  rw [coe_smul,C.over.smul (),map_inv₀,hc,inv_mul_le_iff₀ (pos_of_ne_zero hn),mul_one] at ht
  exact ht

theorem spherical_finite [FiniteDimensional K L] (hs : Spherical v) (ho : Surjective v)
    (hw : ∀ b, w (algebraMap K L b) = v b) : Spherical w := by
  have ht : Over v (fun _ : Unit => w) := fun _ => hw
  let V := (⊤ : Submodule K L)
  obtain ⟨l,⟨C⟩⟩ := coordinates_of_split (V := V) ht ho hs
    (top_splits ht ho (fun _ _ _ => Subsingleton.elim _ _))
  intro s h
  let x (i : s) : V := ⟨i.val.1,mem_top⟩
  let D (a : Fin (finrank K V)) := Set.range fun i : s => (C.f (x i) a,i.val.2)
  have hc (a) : ∃ y, ∀ i : s, v (y - C.f (x i) a) ≤ i.val.2 := by
    obtain ⟨y,hy⟩ := hs (D a) (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      have he := C.small a (x i - x j)
      rw [map_sub,Pi.sub_apply] at he
      exact he.trans (h _ i.property _ j.property))
    exact ⟨y,fun i => hy _ ⟨i,rfl⟩⟩
  choose y hy using hc
  obtain ⟨z,hz⟩ := (C.bijective (Fintype.card_fin _).symm).surjective y
  refine ⟨z.val,fun b hb => ?_⟩
  apply C.bound (z - x ⟨b,hb⟩)
  intro a
  rw [map_sub,Pi.sub_apply,hz]
  exact hy a _

theorem root_finite (ho : Surjective v) (hr : RootClosed v)
    (hw : ∀ b, w (algebraMap K L b) = v b) : RootClosed w := by
  intro a n hn
  obtain ⟨b,hb⟩ := ho (w a)
  obtain ⟨c,hc⟩ := hr b n hn
  exact ⟨algebraMap K L c,by rw [hw,hc,hb]⟩

end AWC.Valued
