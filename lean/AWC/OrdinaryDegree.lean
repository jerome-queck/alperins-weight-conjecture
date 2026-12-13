module

public import AWC.TransferScalar
public import TauCeti.RepresentationTheory.CharacterTable.Degree
public import Mathlib.RepresentationTheory.Maschke

/-! # The ordinary transfer scalar and trace coordinates in characteristic zero -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

def degree (X : SimpleClass k G) := Module.finrank k (M X)
def index (X : SimpleClass k G) := Nat.card G / degree X

theorem degree_pos (X : SimpleClass k G) : 0 < degree X := Module.finrank_pos

variable [IsAlgClosed k] [CharZero k]

omit [Finite G] in
theorem degree_dvd (X : SimpleClass k G) : degree X ∣ Nat.card G := by
  rw [degree,X.out.ρ.asModuleEquiv.finrank_eq]
  exact X.out.ρ.finrank_dvd_card

omit [Finite G] in
theorem index_mul (X : SimpleClass k G) : index X * degree X = Nat.card G :=
  Nat.div_mul_cancel (degree_dvd X)

theorem factor_eq_cast (X : SimpleClass k G) : factor X = (index X : k) := by
  apply mul_right_cancel₀ (show (degree X : k) ≠ 0 from Nat.cast_ne_zero.mpr (degree_pos X).ne')
  rw [← Nat.cast_mul,index_mul]
  exact factor_dim X

def coord : (ConjClasses G → k) ≃ₗ[k] (SimpleClass k G → k) := by
  apply LinearEquiv.ofBijective (traces.comp liftClasses)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    have h : classes (liftClasses v) = 0 := by
      refine cyclic_descent classes.toAddMonoidHom classes_cyclic ?_ hv
      intro a ha
      have e := (act_zero_iff a).mp ha
      rw [IsSemisimpleRing.jacobson_eq_bot] at e
      rw [show a = 0 from e,map_zero]
    rwa [classes_lift] at h
  · intro t
    obtain ⟨a,rfl⟩ := traces_surjective t
    exact ⟨classes a,factors_classes traces traces_cyclic a⟩

theorem coord_apply (v : ConjClasses G → k) : coord v = traces (liftClasses v) := rfl

theorem simple_card (k G : Type u) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Nat.card (SimpleClass k G) = Nat.card (ConjClasses G) := by
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ := Fintype.ofFinite (SimpleClass k G)
  have h := (coord (k:=k) (G:=G)).finrank_eq
  rw [Module.finrank_pi,Module.finrank_pi] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h]

end AWC.Ordinary
