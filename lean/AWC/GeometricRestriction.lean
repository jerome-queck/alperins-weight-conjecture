module

public import AWC.GeometricDegree

/-! # The geometric group is the Galois group after extending constants -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]

def pull (K C B U : Type) [Field K] [Field C] [Field B] [Field U]
    [Algebra B U] [Algebra B E] [Algebra B V] [Algebra U V] [IsScalarTower B E V]
    [IsScalarTower B U V] [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E]
    [Algebra C V] [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V]
    [IsAlgClosed C] [IsGalois B U] :
    Gal(V/E) →* geometric K B U :=
  ((AlgEquiv.restrictNormalHom U).comp (AlgEquiv.restrictScalarsHom B)).codRestrict _ <| by
    intro f x hx
    apply (algebraMap U V).injective
    change algebraMap U V (((f.restrictScalars B).restrictNormal U) x) = _
    rw [AlgEquiv.restrictNormal_commutes]
    obtain ⟨c,hc⟩ := algebraic_const (K:=K) (C:=C)
      ((hx.isIntegral.map (IsScalarTower.toAlgHom K U V)).isAlgebraic)
    change algebraMap C V c = algebraMap U V x at hc
    rw [← hc,IsScalarTower.algebraMap_apply C E V]
    exact f.commutes _

omit [FiniteDimensional B U] [FiniteDimensional E V] [IsGalois E V] in
theorem pull_apply (f : Gal(V/E)) (x : U) :
    algebraMap U V ((pull K C B U f).val x) = f (algebraMap U V x) :=
  (f.restrictScalars B).restrictNormal_commutes U x

omit [FiniteDimensional B U] [FiniteDimensional E V] [IsGalois E V] in
theorem pull_inj (h : constantCompositum U C V = ⊤) :
    Injective (pull K C B U (V:=V) (E:=E)) := by
  intro f g he
  have hh : f.toRingEquiv.toRingHom = g.toRingEquiv.toRingHom := by
    apply compositum_ext h
    · intro x
      change f (algebraMap U V x) = g (algebraMap U V x)
      rw [← pull_apply (K:=K) (C:=C) (B:=B),he,pull_apply]
    · intro c
      rw [IsScalarTower.algebraMap_apply C E V]
      exact (f.commutes _).trans (g.commutes _).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x

variable [CharZero K] [Algebra.IsAlgebraic K C]

def geometricEquiv (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤) :
    Gal(V/E) ≃* geometric K B U :=
  MulEquiv.ofBijective (pull K C B U) <| by
    have hi := pull_inj (K:=K) (B:=B) (E:=E) hv
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
    rw [IsGalois.card_aut_eq_finrank]
    exact geometric_degree he hv

end AWC.Arithmetic
