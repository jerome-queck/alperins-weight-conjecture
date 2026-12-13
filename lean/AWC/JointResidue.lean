module

public import AWC.RankReduction
public import AWC.PlaceConnected
public import Mathlib.LinearAlgebra.Pi

/-! # Reducing to a product of residue fields -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Submodule Function
variable {K Γ E I A : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {w : I → Valuation E Γ} {V : Submodule K E}
variable {k : Type*} [Field k] {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]

structure Places (v : Valuation K Γ) (w : I → Valuation E Γ)
    (k : Type*) [Field k] (F : I → Type*) [∀ i, Field (F i)] [∀ i, Algebra k (F i)] where
  over : Over v w
  base : Reduction v k
  res : ∀ i, Reduction (w i) (F i)
  compat : ∀ c, v c ≤ 1 → ∀ i,
    (res i).red (algebraMap K E c) = algebraMap k (F i) (base.red c)

def box (U : ∀ i, Submodule k (F i)) := Submodule.pi Set.univ U

theorem mem_box {U : ∀ i, Submodule k (F i)} {x : ∀ i, F i} :
    x ∈ box U ↔ ∀ i, x i ∈ U i := by simp only [box,mem_pi,Set.mem_univ,true_implies]

def boxEquiv (U : ∀ i, Submodule k (F i)) : box U ≃ₗ[k] (∀ i, U i) where
  toFun x i := ⟨x.val i,mem_box.mp x.property i⟩
  invFun y := ⟨fun i => (y i).val,mem_box.mpr fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance box_finite [Finite I] (U : ∀ i, Submodule k (F i))
    [∀ i, FiniteDimensional k (U i)] : FiniteDimensional k (box U) :=
  FiniteDimensional.of_injective (boxEquiv U).toLinearMap (boxEquiv U).injective

theorem box_dim [Fintype I] (U : ∀ i, Submodule k (F i)) [∀ i, FiniteDimensional k (U i)] :
    finrank k (box U) = ∑ i, finrank k (U i) :=
  (boxEquiv U).finrank_eq.trans (finrank_pi_fintype k)

namespace Places
variable (P : Places v w k F)

def joint : ResidualMap v w k (∀ i, F i) where
  over := P.over
  map x i := (P.res i).red x
  zero := funext fun i => (P.res i).at_zero
  add hx hy := funext fun i => (P.res i).add (hx _) (hy _)
  scale a := by
    obtain ⟨c,hc,rfl⟩ := P.base.onto a
    refine ⟨c,hc,fun x hx => funext fun i => ?_⟩
    change (P.res i).red (c • x) = P.base.red c • (P.res i).red x
    rw [Algebra.smul_def, (P.res i).mul (by rwa [P.over i]) (hx _),
      P.compat _ hc,Algebra.smul_def]
  close hx hy he i := ((P.res i).eq (hx i) (hy i)).mp (congrFun he i)

def InSpace (V : Submodule K E) (U : ∀ i, Submodule k (F i)) : Prop :=
  ∀ x : V, Bounded w x.val → ∀ i, (P.res i).red x.val ∈ U i

variable {P} {U : ∀ i, Submodule k (F i)}

theorem InSpace.fits (h : P.InSpace V U) : P.joint.Fits V (box U) :=
  fun x hb => mem_box.mpr (h x hb)

theorem single (h : P.joint.Full V (box U)) (i : I) (z : F i) (hz : z ∈ U i) :
    ∃ x : V, Bounded w x.val ∧ (P.res i).red x.val = z ∧ ∀ j, j ≠ i → w j x.val < 1 := by
  classical
  have hu : Pi.single i z ∈ box U := by
    apply mem_box.mpr
    intro j
    by_cases he : j = i
    · subst j; simpa
    rw [Pi.single_eq_of_ne he]
    exact (U j).zero_mem
  obtain ⟨x,hx,he⟩ := h _ hu
  refine ⟨x,hx,(congrFun he i).trans (Pi.single_eq_same _ _), fun j hj => ?_⟩
  exact ((P.res j).zero (hx j)).mp ((congrFun he j).trans (Pi.single_eq_of_ne hj _))

theorem InSpace.splits (h : P.InSpace V U) (hf : P.joint.Full V (box U)) : Splits w V := by
  intro i x hx
  obtain ⟨y,hy,he,hs⟩ := single hf i _ (h x hx i)
  exact ⟨y,((P.res i).eq (hx i) (hy i)).mp he.symm,hs⟩

end Places
end AWC.Valued
