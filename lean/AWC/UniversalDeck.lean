-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.GlueBundle
public import Mathlib.Data.FunLike.Fintype

/-! # Connectivity follows from generation by the transition labels -/

@[expose] public section
noncomputable section
namespace AWC.Surface

section
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

theorem invariant {V : Set Y} (hV : IsClopen V) (h0 : k 0 = 1)
    (hg : Subgroup.closure (range k) = ⊤) (g : H) :
    ∀ h, contains s k V false (g * h) ↔ contains s k V false h := by
  have hmem : g ∈ Subgroup.closure (range k) := hg.symm ▸ Subgroup.mem_top _
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    intro h
    rw [transport s k hV]
    simpa only [h0,one_mul] using (transport s k hV 0 h).symm
  | one => simp
  | mul x y _ _ ih jh => intro h; rw [mul_assoc,ih,jh]
  | inv x _ ih => intro h; simpa using (ih (x⁻¹ * h)).symm

theorem at_coord (x : Y) : slice s k (idx s x.1) (coord s k x) x.1 = x := by
  change (⟨x.1, change (H:=H) s k (idx s x.1) (idx s x.1) x.1 (coord s k x)⟩ : Y) = x
  rw [change,inv_mul_cancel_left]
  rfl

theorem connected (h0 : k 0 = 1) (hg : Subgroup.closure (range k) = ⊤) :
    ConnectedSpace Y := by
  obtain ⟨x,_⟩ := strip_point s 0
  refine connectedSpace_iff_clopen.mpr ⟨⟨slice s k false 1 x⟩,fun V hv => ?_⟩
  have he (y : Y) : y ∈ V ↔ contains s k V false 1 := by
    have h := contains_iff s k hv _ (coord s k y) (idx_mem s y.1)
    rw [at_coord] at h
    rw [← h]
    have h' : contains s k V false (coord s k y) ↔ contains s k V false 1 := by
      simpa only [mul_one] using invariant s k hv h0 hg (coord s k y) 1
    cases idx s y.1
    · exact h'
    · rw [← transport s k hv 0,h0,one_mul]
      exact h'
  by_cases ht : contains s k V false 1
  · exact .inr (eq_univ_of_forall fun y => (he y).mpr ht)
  · exact .inl (eq_empty_of_forall_notMem fun y => mt (he y).mp ht)

theorem regular [Finite H] (h0 : k 0 = 1) (hg : Subgroup.closure (range k) = ⊤) :
    RegularCover (range (base s)) H := by
  refine ⟨Y,inferInstance,hausdorff s k,connected s k h0 hg,project s k,proj s k,
    ⟨deck s k⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (Nat.card_congr (even s k x).fiberHomeomorph.toEquiv).symm

end Gluing

end

/-! ## A finite group realizing every assignment to the free generators -/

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
    let _ := FunLike.finite (D →* W)
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective e hi

theorem regular_large {n : ℕ} (s : Atlas n) (W : Type) [Group W] [Finite W] :
    ∃ (H : Type) (_ : Group H), RegularCover (range (Gluing.base s)) H ∧
      Nat.card W ^ n ≤ Nat.card (H →* W) := by
  obtain ⟨H,_,_,k,h0,hg,hc⟩ := universal_group n W
  let _ : TopologicalSpace H := ⊥
  let _ : DiscreteTopology H := ⟨rfl⟩
  exact ⟨H,inferInstance,Gluing.regular s k h0 hg,hc⟩

end AWC.Surface
