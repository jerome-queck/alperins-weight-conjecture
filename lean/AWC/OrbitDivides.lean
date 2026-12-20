-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas

/-! # Summing weights on a permutation all of whose periods satisfy a divisibility -/

@[expose] public section
namespace AWC
open Function Finset Equiv
variable {α : Type*} {f : α → α} {s : Finset α}

/-- Split a stable set into cycles, summing the constant value on each cycle. -/
theorem orbit_divides (hi : Injective f) (w : α → ℤ) (hw : ∀ x, w (f x) = w x)
    {m : ℤ} (hd : ∀ x ∈ s, ∀ n, f^[n] x = x → m ∣ (n:ℤ)*w x) (hs : ∀ x ∈ s, f x ∈ s) :
    m ∣ ∑ x ∈ s, w x := by
  classical
  let g : s → s := fun i => ⟨f i, hs i i.property⟩
  have hg : Injective g := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  let σ : Perm s := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  have h : Semiconj (fun i : s => i.val) σ f := fun _ => rfl
  let c := Quotient.mk (Perm.SameCycle.setoid σ)
  rw [← sum_attach, ← sum_fiberwise_of_maps_to (g := c) (s := s.attach)
    (t := s.attach.image c) (fun i hi => mem_image_of_mem _ hi)]
  refine dvd_sum fun y hy => ?_
  obtain ⟨a, _, rfl⟩ := mem_image.mp hy
  let T := s.attach.filter fun i => c i = c a
  have mem (i : s) : i ∈ T ↔ c a = c i := by simp [T, eq_comm]
  have ha := (mem a).mpr rfl
  have hT : σ.IsCycleOn T := by
    have hm : Set.MapsTo σ (T : Set s) T := fun i hi => (mem _).mpr (Quotient.sound
      (Perm.sameCycle_apply_right.mpr (Quotient.exact ((mem i).mp hi))))
    exact ⟨(T.finite_toSet.injOn_iff_bijOn_of_mapsTo hm).mp σ.injective.injOn,
      fun i hi j hj => Quotient.exact (((mem i).mp hi).symm.trans ((mem j).mp hj))⟩
  have move (n : ℕ) : f^[n] a.val = (σ ^ n) a := (h.iterate_right n a).symm
  have he (i : s) (hi : i ∈ T) : w i.val = w a.val := by
    obtain ⟨n, -, rfl⟩ := hT.exists_pow_eq ha hi
    rw [← move]
    simpa using (show Semiconj w f id from hw).iterate_right n a.val
  rw [sum_congr rfl (g := fun _ => w a.val) he, sum_const, nsmul_eq_mul]
  exact hd _ a.property T.card ((move _).trans (congrArg Subtype.val (hT.pow_card_apply ha)))

end AWC
