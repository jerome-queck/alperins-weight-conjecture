-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Transfer
public import AWC.Brauer
public import AWC.Projective

/-!
# The Higman ideal

Transfer detects only the classes with centralizer of order prime to p.
On such classes taking a sufficiently large p-power on representatives
does not fuse any new classes. This lets the transfer factor through the
joint trace. Its image acts precisely on the projective simple modules.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem order_dvd_cent {x y : G} (h : Commute x y) : orderOf x ∣ centSize y := by
  rw [← Nat.card_zpowers]
  exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr h))

theorem classes_transfer {R : Type*} [CommRing R] (a b : R[G]) :
    classes (transfer a * b) = classes (a * transfer b) := by
  let _ := Fintype.ofFinite G
  rw [transfer_apply, transfer_apply, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Equiv.inv_apply, inv_inv]
  simp only [mul_assoc]
  rw [classes_cyclic, mul_assoc, mul_assoc]

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]

omit hp in
theorem transfer_support (a : k[G]) (x : G) (h : p ∣ centSize x) :
    (transfer a).coeff x = 0 := by
  rw [transfer_coeff, (CharP.cast_eq_zero_iff k p _).mpr h, zero_mul]

omit hp in
theorem mem_higman {d : k[G]} (hc : Central d)
    (hs : ∀ x : G, p ∣ centSize x → d.coeff x = 0) : ∃ a, transfer a = d := by
  let f (i : ConjClasses G) := d.coeff (rep i) / (centSize (rep i) : k)
  refine ⟨liftClasses f, ?_⟩
  ext x
  rw [transfer_coeff, classes_lift]
  dsimp only [f]
  rw [hc.coeff (mk_rep _), centSize_eq (mk_rep _)]
  by_cases h : p ∣ centSize x
  · rw [hs x h, zero_div, mul_zero]
  exact mul_div_cancel₀ _ ((CharP.cast_eq_zero_iff k p _).not.mpr h)

section Simple
variable {k G : Type u} [Field k] [Group G] [Finite G]

theorem projective_iff (X : SimpleClass k G) :
    X ∈ ProjectiveClasses k G ↔ Module.Projective k[G] (M X) := by
  constructor
  · rintro ⟨S, hS, hP⟩
    obtain ⟨e⟩ := Irrep.moduleEquiv (S := S) (T := X.out) (hS.trans (Quotient.out_eq X).symm)
    exact Module.Projective.of_equiv' e
  · exact fun h => ⟨X.out, Quotient.out_eq X, h⟩

theorem transfer_action [Fintype G] (X : SimpleClass k G) (a : k[G]) (v : M X) :
    act X (transfer a) v =
      ∑ g : G, single g (1 : k) • (act X a) (single g⁻¹ (1 : k) • v) := by
  rw [transfer_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul, map_mul]; rfl

theorem projective_of_transfer (X : SimpleClass k G) (a : k[G]) (h : act X (transfer a) = 1) :
    X ∈ ProjectiveClasses k G := by
  let _ := Fintype.ofFinite G
  rw [projective_iff, higman (k := k) (G := G)]
  exact ⟨act X a, fun v => by rw [← transfer_action, h]; rfl⟩

variable [IsAlgClosed k]

namespace Ordinary
open Function

theorem action_surj (X : SimpleClass k G) : Surjective (act X) := by
  classical
  intro A
  obtain ⟨a,ha⟩ := simultaneous_density (k:=k) (G:=G) (Pi.single X A)
  exact ⟨a,(ha X).trans (Pi.single_eq_same _ _)⟩

theorem central_scalar (X : SimpleClass k G) {a : k[G]} (ha : Central a) :
    ∃ c : k, act X a = c • 1 := by
  let e : Module.End k[G] (M X) :=
    { toFun := act X a
      map_add' := map_add _
      map_smul' := fun b v => by simp only [act_apply,RingHom.id_apply,← mul_smul,ha b] }
  obtain ⟨c,hc⟩ := schur X e
  exact ⟨c,LinearMap.ext hc⟩

end Ordinary

theorem transfer_of_projective (X : SimpleClass k G) (h : X ∈ ProjectiveClasses k G) :
    ∃ a : k[G], act X (transfer a) = 1 := by
  classical
  let _ := Fintype.ofFinite G
  rw [projective_iff, higman (k := k) (G := G)] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨a,rfl⟩ := Ordinary.action_surj X t
  exact ⟨a, LinearMap.ext fun v => by rw [transfer_action]; exact ht v⟩

theorem transfer_on_nonprojective (X : SimpleClass k G) (h : X ∉ ProjectiveClasses k G)
    (a : k[G]) : act X (transfer a) = 0 := by
  obtain ⟨c,hc⟩ := Ordinary.central_scalar X (transfer_central a)
  by_cases hz : c = 0
  · rw [hc, hz, zero_smul]
  exact (h (projective_of_transfer X (c⁻¹ • a) (by
    rw [map_smul, map_smul, hc, inv_smul_smul₀ hz]))).elim

variable [CharP k p]

/-- A p-regular class with centralizer of order prime to p has no other class above it
under extraction of the regular part. Its coordinate is read from the traces. -/
theorem coord_from_traces {x : G} (hx : ¬ p ∣ centSize x) (a : k[G]) :
    classes a (ConjClasses.mk x) = (traceEquiv p).symm (traces a)
      (regularMk x (fun h => hx (h.trans (order_dvd_cent (Commute.refl _))))) := by
  let i := regularMk x (fun h : p ∣ orderOf x => hx (h.trans (order_dvd_cent (Commute.refl _))))
  obtain ⟨s, _, hs⟩ := exists_extracts p G 0
  have he : classCoord (k:=k) i.val =
      (LinearMap.proj i).comp ((traceEquiv p).symm.toLinearMap.comp traces) := by
    apply group_ext
    intro y
    let j := regularMk _ (hs.regular y)
    change classes _ i.val = (traceEquiv p).symm (traces (of k G y)) i
    rw [classes_of, ← table_basis hs y]
    change _ = (traceEquiv p).symm (traceEquiv p (basisVec k j)) i
    rw [LinearEquiv.symm_apply_apply]
    by_cases hy : p ∣ orderOf y
    · have hf : i ≠ j := by
        intro h
        have h' : ConjClasses.mk x = ConjClasses.mk (y ^ (p^s)) := congrArg Subtype.val h
        rw [centSize_eq h'] at hx
        exact hx (hy.trans (order_dvd_cent (Commute.self_pow _ _)))
      rw [basisVec_ne hf, basisVec_ne]
      exact fun h => i.property (by rwa [order_congr (mk_rep i.val),order_congr h])
    have hj : j.val = ConjClasses.mk y := congrArg ConjClasses.mk (hs.fixes y hy)
    rw [← hj]
    by_cases h : i = j
    · rw [h,basisVec_self,basisVec_self]
    rw [basisVec_ne h,basisVec_ne (mt Subtype.ext h)]
  exact LinearMap.congr_fun he a

theorem transfer_kill (p : ℕ) [hp : Fact p.Prime] [CharP k p] {a : k[G]} (ha : traces a = 0) :
    transfer a = 0 := by
  ext x
  change (transfer a).coeff x = 0
  by_cases hx : p ∣ centSize x
  · exact transfer_support a x hx
  rw [transfer_coeff, coord_from_traces hx, ha, map_zero, Pi.zero_apply, mul_zero]

end Simple
end AWC
