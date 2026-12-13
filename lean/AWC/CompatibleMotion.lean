module

public import AWC.ReduceMotion
public import AWC.ProlongationOrbit
public import AWC.BranchIndex

/-! # Lifting a symmetry through the residue of a Galois cover -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}

open Curve
variable [Algebra B Y] [Algebra E L]
    {τ : Y ≃+* Y} {σ : B ≃+* B} {ρ : E ≃+* E} {δ : L ≃+* L}

theorem Prolongation.extends_motion (P : Prolongation r s)
    (h : Extends τ σ) (ht : Lifts s τ δ) (hs : Lifts r σ ρ) :
    Extends δ ρ := by
  intro a
  obtain ⟨x,hx,rfl⟩ := r.onto a
  rw [← P.restrict _ hx,ht.red _ (by rw [P.over];exact hx),h,
    P.restrict _ (by rw [hs.val]; exact hx),hs.red _ hx]

theorem Prolongation.exists_extension [FiniteDimensional B Y] [IsGalois B Y]
    (P : Prolongation r s) (ho : Surjective u) (h : Extends τ σ) (hs : Lifts r σ ρ) :
    ∃ δ : L ≃+* L, Extends δ ρ := by
  let t := w.comap τ.toRingHom
  have ht (b : B) : t (algebraMap B Y b) = u b := by
    change w (τ (algebraMap B Y b)) = _
    rw [h,P.over,hs.val]
  obtain ⟨g,hg⟩ := prolongation_orbit ho P.over ht
  let f := g.symm.toRingEquiv.trans τ
  have hf (y : Y) : w (f y) = w y := by
    change t (g.symm y) = _
    rw [← hg,g.apply_symm_apply]
  have he : Extends f σ := by
    intro b
    change τ (g.symm (algebraMap B Y b)) = _
    rw [g.symm.commutes,h]
  obtain ⟨δ,hδ⟩ := reduce_motion s f hf
  exact ⟨δ,P.extends_motion he hδ hs⟩

end AWC.Valued
