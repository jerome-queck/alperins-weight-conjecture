-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Cocenter

/-! # The scalar factor in the transfer of a matrix on a simple module -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap TauCeti
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k]

/-- A matrix of trace zero is a sum of commutators. Lift those
commutators and use cyclicity of the transfer. -/
theorem transfer_zero (X : SimpleClass k G) (a : k[G]) (h : traces a X = 0) :
    act X (transfer a) = 0 := by
  let _ := Fintype.ofFinite G
  let B := Module.finBasis k (M X)
  let φ := (toMatrixAlgEquiv B).toAlgHom.comp (act X)
  have onto : Surjective φ := (toMatrixAlgEquiv B).surjective.comp (action_surj X)
  have hc : commutatorSubmodule k _ ≤ (ker transfer).map φ.toLinearMap := by
    apply commutatorSubmodule_le_iff.mpr
    intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact ⟨u*v-v*u, mem_ker.mpr (by rw [map_sub, transfer_cyclic, sub_self]), by simp⟩
  rw [traces_apply, trace_eq_matrix_trace k B] at h
  obtain ⟨b, hb, he⟩ := hc ((mem_commutatorSubmodule_matrix_iff (a := φ a)).mpr h)
  have hab : act X b = act X a := (toMatrixAlgEquiv B).injective he
  change transfer b = 0 at hb
  rw [← show act X (transfer b) = act X (transfer a) from by
    ext v; rw [transfer_action, transfer_action, hab], hb, map_zero]

theorem factor_exists (X : SimpleClass k G) :
    ∃ c : k, ∀ a : k[G], act X (transfer a) = (traces a X * c) • 1 := by
  obtain ⟨b,hb⟩ := traces_surjective (fun _ : SimpleClass k G => (1 : k))
  obtain ⟨c,hc⟩ := central_scalar X (transfer_central b)
  refine ⟨c,fun a => ?_⟩
  have h := transfer_zero X (a - traces a X • b) (by simp [hb])
  rwa [map_sub, map_smul, map_sub, map_smul, hc, smul_smul, sub_eq_zero] at h

def factor (X : SimpleClass k G) := (factor_exists X).choose

theorem transfer_eq (X : SimpleClass k G) (a : k[G]) :
    act X (transfer a) = (traces a X * factor X) • 1 := (factor_exists X).choose_spec _

theorem factor_ne (X : SimpleClass k G) :
    factor X ≠ 0 ↔ X ∈ ProjectiveClasses k G := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a,ha⟩ := traces_surjective (fun _ : SimpleClass k G => (1:k))
    have he := transfer_on_nonprojective X hn a
    rw [transfer_eq,ha,one_mul,smul_eq_zero] at he
    exact h (he.resolve_right one_ne_zero)
  intro hp h
  obtain ⟨a,ha⟩ := transfer_of_projective X hp
  rw [transfer_eq,h,mul_zero,zero_smul] at ha
  exact zero_ne_one ha

theorem factor_dim (X : SimpleClass k G) :
    factor X * (Module.finrank k (M X) : k) = (Nat.card G : k) := by
  let _ := Fintype.ofFinite G
  apply (smul_left_inj (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)).mp
  rw [mul_comm, ← trace_one, ← map_one (act X), ← traces_apply, map_one (act X), ← transfer_eq]
  simp only [transfer_apply, central_one.conj, Finset.sum_const, Finset.card_univ,
    map_nsmul, map_one, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]

end AWC.Ordinary
