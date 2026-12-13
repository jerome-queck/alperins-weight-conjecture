module

public import AWC.RRMark

/-! # Pole data from a function field and its marked places -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {I J : Type*} {p s : ℕ} {x : Lˣ} {c : I → S}

namespace Marks

variable [ExpChar L p] [ExpChar S p] [Fintype J]

def data (M : Marks C x c) (hf : IsFunctionField C L) (N : ℕ)
    (A : CoordinateSystem p s (x:L) c J) :
    PoleData (Power.standard S L p s) I (J × Fin (p^s)) where
  col i := col (p^s) (algebraMap S L ∘ A.b) (localCoord (x:L) c i)
  B := sections S (N • Divisor.poles hf x)
  R i := (regularAt (M.P i)).restrictScalars S
  D i t := sections S (grow (N • Divisor.poles hf x) (M.P i) (t.2.val*M.r i/(p^s)))
  ind := A.independent
  change i j t := A.change i j (Submodule.subset_span ⟨t,rfl⟩)
  le _ _ := grow_le _ _ _
  regular i := rr_regular (by rw [WeilDivisor.coeff_nsmul,M.outside,mul_zero])
  away i j hij t := rr_regular (by
    rw [grow_away (M.distinct.ne hij.symm),WeilDivisor.coeff_nsmul,M.outside,mul_zero])
  meet i t := grow_meet (by rw [WeilDivisor.coeff_nsmul,M.outside,mul_zero])

variable (M : Marks C x c) (hf : IsFunctionField C L) (N : ℕ)
    (A : CoordinateSystem p s (x:L) c J)

def f (S : Type*) [Field S] [Algebra S C] (P : Place C L) := finrank S C * P.degree

theorem data_dim (h : largeEnough S (N • Divisor.poles hf x)) (i : I)
    (t : J × Fin (p^s)) :
    finrank S ((M.data hf N A).D i t) =
      finrank S (M.data hf N A).B + (t.2.val * M.r i / p^s) * f S (M.P i) :=
  grow_dim h _ _

theorem data_le {Z : Submodule (iterateFrobenius S p s).fieldRange L}
    (hz : ∀ i (t : J × Fin (p^s)) (y : L),
      let z := y ^ (p^s) * (algebraMap S L (A.b t.1) * localCoord (x:L) c i ^ t.2.val)
      z ∈ sections S (((N+1)*p^s) • Divisor.poles hf x) → z ∈ Z)
    (i : I) : (M.data hf N A).extra i ≤ Z := by
  apply Power.space_le
  intro t y hy
  have ht := M.term hf i (N := N) (pow_pos (expChar_pos L p) s) t.2.isLt.le (A.b t.1) hy
  exact hz i t y ht

end Marks
end AWC.Curve
