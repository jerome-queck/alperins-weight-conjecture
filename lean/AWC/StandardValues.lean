module

public import AWC.MaximalImmediate
public import AWC.Ultrametric

/-! # Recovering a valuation in the original value group -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter IntermediateField
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]

theorem spherical_countable [Countable Γ] (v : Valuation K Γ)
    (h : ∀ (I : Set Γ) [Nonempty I] (a : I → K) (r : I → Γ),
      (∀ i j, v (a i - a j) ≤ max (r i) (r j)) → ∃ x, ∀ i, v (x-a i) ≤ r i) :
    Spherical v := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨⟨y,g⟩,hy⟩
  · exact ⟨0,by simp⟩
  let I := Prod.snd '' s
  have hn : Nonempty I := ⟨⟨g,⟨(y,g),hy,rfl⟩⟩⟩
  have hex (i : I) : ∃ a, (a,i.val) ∈ s := by
    obtain ⟨⟨a,b⟩,hm,he⟩ := i.property
    exact ⟨a,he ▸ hm⟩
  choose a ha using hex
  obtain ⟨x,hx⟩ := h I a Subtype.val (fun i j => hs _ (ha i) _ (ha j))
  refine ⟨x,?_⟩
  rintro ⟨z,b⟩ hz
  let i : I := ⟨b,_,hz,rfl⟩
  have hh : v (a i-z) ≤ b := (hs _ (ha i) _ hz).trans (max_le le_rfl le_rfl)
  exact (show x - z = x - a i + (a i-z) by abel) ▸ (v.map_add_le (hx i) hh)

namespace Hyper

def embed (K : Type*) [Field K] : K →+* Hyper K where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem standard (v : Valuation K (Hyper Γ))
    (h : ∀ x : K, ∃ γ : Γ, Germ.const γ = v x) :
    ∃ w : Valuation K Γ, ∀ x, Germ.const (w x) = v x := by
  choose f hf using h
  have hm : ∀ x y, f (x*y) = f x * f y := by
    intro x y
    apply (Germ.const_inj (l := U)).mp
    change Germ.const (l := U) (f (x*y)) = Germ.const (f x) * Germ.const (f y)
    rw [hf,hf,hf,map_mul]
  have hle (x y : K) : f x ≤ f y ↔ v x ≤ v y := by
    rw [← hf,← hf,Germ.const_le_iff]
  refine ⟨{ toFun := f
            map_zero' := Germ.const_inj.mp ((hf 0).trans (map_zero v))
            map_one' := Germ.const_inj.mp ((hf 1).trans (map_one v))
            map_mul' := hm
            map_add_le_max' := ?_ },hf⟩
  intro x y
  exact le_max_iff.mpr ((le_max_iff.mp (v.map_add x y)).imp (hle _ _).mpr (hle _ _).mpr)

end Hyper
end AWC.Valued
