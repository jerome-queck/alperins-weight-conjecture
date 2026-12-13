module

public import AWC.RRData

/-! # Sections pulled back from the base field -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]


def liftUnit (L : Type*) [Field L] [Algebra E L] (x : Eˣ) : Lˣ :=
  Units.map (algebraMap E L : E →* L) x

theorem pole_degree [FiniteDimensional S C] [FiniteDimensional E L]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (x : Eˣ) :
    (finrank S C : ℤ) * Divisor.degree (Divisor.poles hL (liftUnit L x)) =
      finrank E L * Divisor.degree (Divisor.poles hE x) := by
  rw [liftUnit, ← Divisor.conorm_poles C L hE hL,Divisor.finrank_mul_degree_conorm _ _ hE]

variable {k : Type*} [Field k] [Algebra k S] [Algebra k E] [Algebra k L]
  [IsScalarTower k S E] [IsScalarTower k S L]

def target (k L : Type*) [Field k] [Field L] [Algebra E L] [Algebra S L] [IsScalarTower S E L]
    [Algebra k S] [Algebra k E] [Algebra k L] [IsScalarTower k S E] [IsScalarTower k S L]
    (D : Divisor S E) : Submodule k L :=
  ((riemannRochSpace D).restrictScalars k).map
    ((IsScalarTower.toAlgHom S E L).toLinearMap.restrictScalars k)

theorem target_finite [FiniteDimensional k S] (hE : IsFunctionField S E) (D : Divisor S E) :
    FiniteDimensional k (target k L D) := by
  let _ := finiteDimensional_riemannRochSpace hE D
  let _ : FiniteDimensional k ((riemannRochSpace D).restrictScalars k) :=
    FiniteDimensional.trans k S (riemannRochSpace D)
  unfold target
  infer_instance

theorem target_dim [FiniteDimensional k S] (hE : IsFunctionField S E) (D : Divisor S E) :
    finrank k (target k L D) ≤ finrank k S * D.dim := by
  let _ := finiteDimensional_riemannRochSpace hE D
  let _ : FiniteDimensional k ((riemannRochSpace D).restrictScalars k) :=
    FiniteDimensional.trans k S (riemannRochSpace D)
  rw [Divisor.dim_def, finrank_mul_finrank]
  exact Submodule.finrank_map_le _ _

theorem target_mem [FiniteDimensional E L] (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (N : ℕ) (x : Eˣ) {z : L} (hz : z ∈ (algebraMap E L).range)
    (hu : z ∈ sections S (N • Divisor.poles hL (liftUnit L x))) :
    z ∈ target k L (N • Divisor.poles hE x) := by
  obtain ⟨y,rfl⟩ := hz
  exact ⟨y,(mem_riemannRochSpace_nsmul_poles_map_iff hE hL N x y).mp hu,rfl⟩

end AWC.Curve
