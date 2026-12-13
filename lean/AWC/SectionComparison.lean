module

public import AWC.JointResidue

/-!
# The section comparison and connectedness from equality

Here V is a generic space of sections, U i its special analogues.
For connectedness, products must reduce into spaces T i, typically the
spaces for twice the divisor. The local multiplier hypothesis follows
from having a section attaining the pole bound at each place.
-/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}
variable {k : Type*} [Field k] {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

theorem multiplier {L Λ J : Type*} [Field L] [LinearOrderedCommGroupWithZero Λ]
    (r : J → Valuation L Λ) (d : J → Λ) {U T : Set L}
    (hu : ∀ x, (∀ j, r j x ≤ d j) → x ∈ U)
    (ht : ∀ x ∈ T, ∀ j, r j x ≤ d j * d j)
    (hg : ∀ j, ∃ y ∈ U, r j y = d j ∧ d j ≠ 0)
    (x : L) (hx : ∀ y ∈ U, x*y ∈ T) : x ∈ U := by
  apply hu
  intro j
  obtain ⟨y,hy,he,hn⟩ := hg j
  have h := ht _ (hx y hy) j
  rw [map_mul, he] at h
  exact le_of_mul_le_mul_right h (pos_of_ne_zero hn)

namespace Places
variable {P : Places v w k F} {U T : ∀ i, Submodule k (F i)}

def ProductFits (P : Places v w k F) (V : Submodule K E)
    (T : ∀ i, Submodule k (F i)) : Prop :=
  ∀ x y : V, Bounded w (x.val*y.val) → ∀ i, (P.res i).red (x.val*y.val) ∈ T i

theorem test (hf : P.joint.Full V (box U)) (ht : P.ProductFits V T)
    (hm : ∀ i x, (∀ y ∈ U i, x*y ∈ T i) → x ∈ U i) : ProductTest w V := by
  intro i x hx h
  have hu : (P.res i).red x.val ∈ U i := by
    apply hm
    intro y hy
    obtain ⟨z,hz,hz',_⟩ := single hf i y hy
    obtain ⟨t,ht',hc,hb⟩ := h z hz
    have hty := (((P.res i).eq (hz i) (ht' i)).mpr hc).symm.trans hz'
    have H := ht x t hb i
    rwa [(P.res i).mul hx.le (ht' i),hty] at H
  obtain ⟨z,hz,he,_⟩ := single hf i _ hu
  exact ⟨z,hz, ((P.res i).eq hx.le (hz i)).mp he.symm⟩

variable [Fintype I] [Nonempty I] [FiniteDimensional K V] [∀ i, FiniteDimensional k (U i)]

theorem InSpace.comparison (h : P.InSpace V U) (ho : Surjective v) (hs : Spherical v) :
    finrank K V ≤ ∑ i, finrank k (U i) :=
  (h.fits.dim ho hs).trans_eq (box_dim U)

theorem InSpace.connected (h : P.InSpace V U) (ho : Surjective v) (hs : Spherical v)
    (hn : V ≠ ⊥) (hd : ∑ i, finrank k (U i) ≤ finrank K V)
    (ht : P.ProductFits V T) (hm : ∀ i x, (∀ y ∈ U i, x*y ∈ T i) → x ∈ U i) :
    Subsingleton I := by
  have hf := h.fits.full ho hs ((box_dim U).trans_le hd)
  exact unique_place P.over ho hs hn (h.splits hf) (test hf ht hm)

end Places
end AWC.Valued
