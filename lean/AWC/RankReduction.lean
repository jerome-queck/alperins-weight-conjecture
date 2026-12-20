-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.UnitVector
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Residue maps and reductions of spaces of sections -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

section
variable {k : Type*} [Field k]

structure Reduction (v : Valuation K Γ) (k : Type*) [Field k] where
  red : K → k
  add : ∀ {x y}, v x ≤ 1 → v y ≤ 1 → red (x+y) = red x + red y
  mul : ∀ {x y}, v x ≤ 1 → v y ≤ 1 → red (x*y) = red x * red y
  zero : ∀ {x}, v x ≤ 1 → (red x = 0 ↔ v x < 1)
  one : red 1 = 1
  onto : ∀ a, ∃ x, v x ≤ 1 ∧ red x = a

def Reduction.change {T : Type*} [Field T] (r : Reduction v k)
    (f : k ≃+* T) : Reduction v T where
  red x := f (r.red x)
  add hx hy := by rw [r.add hx hy,map_add]
  mul hx hy := by rw [r.mul hx hy,map_mul]
  zero hx := (map_eq_zero_iff f f.injective).trans (r.zero hx)
  one := by rw [r.one,map_one]
  onto c := by
    obtain ⟨x,hx,he⟩ := r.onto (f.symm c)
    exact ⟨x,hx,by rw [he,f.apply_symm_apply]⟩

namespace Reduction
open IsLocalRing

abbrev Residue (v : Valuation K Γ) := ResidueField v.valuationSubring

def canonical (v : Valuation K Γ) : Reduction v (Residue v) := by
  classical
  let r := fun x : K => if h : v x ≤ 1 then residue v.valuationSubring ⟨x,h⟩ else 0
  have hr {x} (hx : v x ≤ 1) : r x = residue v.valuationSubring ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨r, fun {x y} hx hy => ?_, fun {x y} hx hy => ?_, fun {x} hx => ?_, ?_, ?_⟩
  · rw [hr hx,hr hy,← map_add,hr (v.map_add_le hx hy)]; rfl
  · have hm : v (x*y) ≤ 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hx zero_le).trans (by rwa [one_mul])
    rw [hr hx,hr hy,← map_mul,hr hm]; rfl
  · rw [hr hx, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  · rw [hr (map_one v).le]
    exact map_one (residue _)
  · intro a
    obtain ⟨x,hx⟩ := residue_surjective (R := v.valuationSubring) a
    exact ⟨x,x.property,(hr x.property).trans hx⟩

variable (r : Reduction v k)
@[simp] theorem at_zero : r.red 0 = 0 :=
  (r.zero (map_zero v ▸ (zero_le : (0 : Γ) ≤ 1))).mpr (by simp)

theorem sub {x y} (hx : v x ≤ 1) (hy : v y ≤ 1) : r.red (x-y) = r.red x - r.red y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← r.add (v.map_sub_le hx hy) hy, sub_add_cancel]

theorem eq {x y} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    r.red x = r.red y ↔ v (x-y) < 1 := by
  rw [← sub_eq_zero, ← r.sub hx hy, r.zero (v.map_sub_le hx hy)]

end Reduction

variable {X : Type*} [AddCommGroup X] [Module k X]

structure ResidualMap (v : Valuation K Γ) (w : I → Valuation E Γ)
    (k X : Type*) [Field k] [AddCommGroup X] [Module k X] where
  over : Over v w
  map : E → X
  add : ∀ {x y}, Bounded w x → Bounded w y → map (x+y) = map x + map y
  zero : map 0 = 0
  scale : ∀ a : k, ∃ b : K, v b ≤ 1 ∧ ∀ x, Bounded w x → map (b • x) = a • map x
  close : ∀ {x y}, Bounded w x → Bounded w y → map x = map y → ∀ i, w i (x-y) < 1

namespace ResidualMap
variable (R : ResidualMap v w k X)

def space (W : Submodule K V) : Submodule k X where
  carrier := {z | ∃ x ∈ W, Bounded w x.val ∧ R.map x.val = z}
  zero_mem' := ⟨0,W.zero_mem,fun i => by simp,R.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,hb,rfl⟩ ⟨y,hy,hc,rfl⟩
    exact ⟨x+y,W.add_mem hx hy,fun i => (w i).map_add_le (hb i) (hc i),R.add hb hc⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,hb,rfl⟩
    obtain ⟨b,hv,h⟩ := R.scale a
    exact ⟨b • x,W.smul_mem b hx,fun i => by
      rw [coe_smul,R.over.smul]; exact (mul_le_mul_of_nonneg_right hv zero_le).trans
        (by rw [one_mul]; exact hb i),h x hb⟩

theorem mono {U W : Submodule K V} (h : U ≤ W) : R.space U ≤ R.space W := by
  rintro _ ⟨x,hx,hb,rfl⟩
  exact ⟨x,h hx,hb,rfl⟩

end ResidualMap

end

/-!
## Reduction preserves linear dimension

For the needed inequality, cut off one coordinate at a time by a bounded
linear functional detecting the reduction of a unit vector.
-/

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
