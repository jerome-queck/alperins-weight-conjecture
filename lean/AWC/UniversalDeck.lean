module

public import AWC.GlueConnected

/-! # A finite group realizing every assignment to the free generators -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Set Function AWC.Sphere

theorem universal_group (n : ℕ) (W : Type) [Group W] [Finite W] :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (k : Fin (n+1) → H),
      k 0 = 1 ∧ Subgroup.closure (range k) = ⊤ ∧ Nat.card W ^ n ≤ Nat.card (H →* W) := by
  let f : Fin n → (Fin n → W) → W := fun i u => u i
  let D := Subgroup.closure (range f)
  let t : Fin n → D := fun i => ⟨f i,Subgroup.subset_closure (mem_range_self i)⟩
  have gen : Subgroup.closure (range t) = ⊤ := by
    apply Subgroup.map_injective D.subtype_injective
    rw [MonoidHom.map_closure,← range_comp,Subgroup.map_top,D.range_subtype]
    rfl
  let k := Fin.cons (α:=fun _ => D) 1 t
  refine ⟨D,inferInstance,inferInstance,k,Fin.cons_zero _ _,?_,?_⟩
  · apply top_unique
    rw [← gen]
    apply Subgroup.closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,Fin.cons_succ _ _ _⟩
  · let e : (Fin n → W) → D →* W := fun u =>
      { toFun := fun x => x.val u
        map_mul' := fun x y => rfl
        map_one' := rfl }
    have hi : Injective e := fun u v h => funext fun i => DFunLike.congr_fun h (t i)
    let _ := Arithmetic.finite_homs D W
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective e hi

theorem regular_large {n : ℕ} (s : Atlas n) (W : Type) [Group W] [Finite W] :
    ∃ (H : Type) (_ : Group H), RegularCover (range (Gluing.base s)) H ∧
      Nat.card W ^ n ≤ Nat.card (H →* W) := by
  obtain ⟨H,_,_,k,h0,hg,hc⟩ := universal_group n W
  let _ : TopologicalSpace H := ⊥
  let _ : DiscreteTopology H := ⟨rfl⟩
  exact ⟨H,inferInstance,Gluing.regular s k h0 hg,hc⟩

end AWC.Surface
