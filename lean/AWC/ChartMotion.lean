module

public import AWC.ChartValue
public import AWC.IndexDivisor

/-! # Testing a lift of a field automorphism on a set of ring generators -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {K B S E Γ R : Type*} [Field K] [Field B] [Field S] [Field E] [CommRing R]
  [Algebra K B] [Algebra S E] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {q : Reduction v S}

namespace Chart
variable (C : Chart q R B E)

variable {σ : B ≃+* B} {ρ : E ≃+* E} {β : K ≃+* K}

theorem at_iff {x : B} {t : E} : C.At x t ↔ C.val x ≤ 1 ∧ C.reduction.red x = t := by
  constructor
  · exact fun h => ⟨h.le,(C.graph h.le).unique h⟩
  rintro ⟨h,rfl⟩; exact C.graph h

theorem motion (hσ : Curve.Extends σ β) (hv : ∀ x, v (β x) = v x)
    (h : ∀ b : R, C.At (σ (C.inc b)) (ρ (C.ev b))) :
    Lifts C.reduction σ ρ := by
  have ht {x : B} {s : E} (hx : C.At x s) : C.At (σ x) (ρ s) := by
    obtain ⟨b,c,hc,rfl,rfl⟩ := hx
    rw [map_div₀,map_div₀]
    exact (h b).div (h c) ((map_ne_zero_iff ρ ρ.injective).mpr hc)
  constructor
  · intro x
    obtain ⟨a,y,t,hy,hn,rfl⟩ := C.factor x
    rw [map_mul,hσ]
    exact ((ht hy).scale ((map_ne_zero_iff _ ρ.injective).mpr hn)).trans
      ((hv a).trans (hy.scale hn).symm)
  · intro x hx
    exact (C.at_iff.mp (ht (C.graph hx))).2.symm

theorem at_pow {x : B} {t : E} (h : C.At x t) (n : ℕ) : C.At (x^n) (t^n) := by
  induction n with
  | zero => simp only [pow_zero];exact C.at_one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

end Chart
end AWC.Valued
