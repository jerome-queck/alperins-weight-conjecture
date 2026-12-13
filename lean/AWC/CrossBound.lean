module

public import AWC.ReductionCoordinates

/-!
# A maximal off-diagonal value

Use inverse images of standard coordinate vectors. A vector supported on
one component has small value at each other component. A single maximum
bounds these values for all such vectors in the integral ball.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}

namespace Coordinates
variable {label : A → I} (C : Coordinates v w V label)

def Supported (i : I) (x : V) : Prop := ∀ a, label a ≠ i → C.f x a = 0

theorem correct (hf : Surjective C.f) (i : I) (y : V) (hy : Bounded w y.val)
    [Fintype I] [Nonempty I] :
    ∃ z : V, Bounded w z.val ∧ C.Supported i z ∧ w i (y.val-z.val) < 1 := by
  classical
  obtain ⟨z,hz⟩ := hf (fun a => if label a = i then C.f y a else 0)
  have hb : Bounded w z.val := C.of_low _ fun a => by
    simp only [hz]
    split
    · exact (C.small _ _).trans (hy _)
    · rw [map_zero]; exact zero_le
  refine ⟨z,hb,fun a ha => by simp [hz,ha],?_⟩
  exact C.low i (y-z) (fun j => (w j).map_sub_le (hy _) (hb _))
    (fun a ha => by simp [hz,ha])

theorem supported_bound [Fintype A] [DecidableEq A] (e : (A → K) →ₗ[K] V)
    (he : ∀ x, e (C.f x) = x) {δ : Γ} (hδ : ∀ a j, label a ≠ j →
      w j (e (Pi.single a 1)).val ≤ δ) {i j : I} (hij : i ≠ j) {x : V}
    (hx : Bounded w x.val) (hs : C.Supported i x) : w j x.val ≤ δ := by
  have hu : ∑ a, C.f x a • e (Pi.single a 1) = x := by
    simp_rw [← map_smul, ← map_sum]
    suffices ∑ a, C.f x a • (Pi.single a 1 : A → K) = C.f x by rw [this,he]
    ext a
    simp [← Pi.single_smul']
  have he' : (∑ a, C.f x a • (e (Pi.single a 1)).val) = x.val := by
    simpa using congrArg (fun z : V => z.val) hu
  rw [← he']
  refine (w j).map_sum_le fun a _ => ?_
  by_cases ha : label a = i
  · rw [C.over.smul]
    exact (mul_le_mul_of_nonneg_right ((C.small a x).trans (hx _)) zero_le).trans
      (by rw [one_mul]; exact hδ a j (ha ▸ hij))
  · rw [hs a ha, zero_smul,map_zero]
    exact zero_le

theorem maximum [Fintype I] [Nontrivial I] [Fintype A] [Nonempty A] (hf : Bijective C.f) :
    ∃ (i : I) (x : V), (∀ a, label a = i → C.f x a = 0) ∧ w i x.val ≠ 0 ∧
      Bounded w x.val ∧ ∀ j l, j ≠ l → ∀ y : V, Bounded w y.val →
        C.Supported j y → w l y.val ≤ w i x.val := by
  classical
  let e := (LinearEquiv.ofBijective C.f hf).symm
  have hef (x : V) : e (C.f x) = x := e.apply_symm_apply x
  have hfe (x : A → K) : C.f (e x) = x := e.symm_apply_apply x
  let t := Finset.univ.filter (fun a : A × I => label a.1 ≠ a.2)
  have ht : t.Nonempty := by
    let a : A := Classical.arbitrary _
    obtain ⟨i,hi⟩ := exists_ne (label a)
    exact ⟨(a,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  obtain ⟨⟨a,i⟩,ha,hm⟩ := t.exists_max_image
    (fun b => w b.2 (e (Pi.single b.1 1)).val) ht
  have hn : label a ≠ i := (Finset.mem_filter.mp ha).2
  let x := e (Pi.single a 1)
  have he : C.f x = Pi.single a 1 := hfe _
  refine ⟨i,x,fun b hb => ?_,(w i).ne_zero_iff.mpr ?_,C.of_low _ ?_,?_⟩
  · rw [he, Pi.single_eq_of_ne (show b ≠ a from fun h => hn (h ▸ hb))]
  · intro h
    have : x = 0 := Subtype.ext h
    simpa [this] using congrFun he a
  · intro b
    rw [he, Pi.single_apply]
    split <;> simp
  · intro j l hj y hy hs
    exact C.supported_bound e.toLinearMap hef (fun b q h => hm (b,q)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) hj hy hs

end Coordinates
end AWC.Valued
