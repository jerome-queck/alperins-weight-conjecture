module

public import Block.Shift

/-! # Regular support of an idempotent times a regular class -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [CharP k p]
    [Group G] [Finite G] {E : k[G]}

def OnRegular (p : ℕ) (a : k[G]) : Prop :=
  ∀ c : ConjClasses G, p ∣ orderOf (rep c) → classes a c = 0

theorem high_regular {s : ℕ} (hs : Extracts p G s) (a : k[G]) :
    OnRegular p (a^(p^s)) := by
  intro c hc
  let F := cyclicPower (p := p) (classCoord (k:=k) c).toAddMonoidHom (classCoord_cyclic c) s
  induction a using on_basis with
  | z => exact map_zero F
  | add a b ha hb =>
    exact (map_add F a b).trans (by rw [show F a = 0 from ha,show F b = 0 from hb,add_zero])
  | smul r a ha => rw [smul_pow,map_smul,Pi.smul_apply,ha,smul_zero]
  | basis x =>
    rw [← map_pow,classes_of]
    apply basisVec_ne
    intro h
    have ho := order_congr ((mk_rep c).trans h)
    exact hs.regular x (ho ▸ hc)

theorem regular_idempotent (he : Central E) (hi : IsIdempotentElem E) (x : G)
    (hx : ¬ p ∣ orderOf x) : OnRegular p (E * of k G x) := by
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  have h := high_regular hs (E * of k G x)
  rwa [(show Commute E (of k G x) from he _).mul_pow,hi.pow_eq (pow_pos hp.out.pos s).ne',
    ← map_pow (of k G),hs.fixes x hx] at h

omit hp [CharP k p] in
theorem regular_embed (v : Regular p G → k) (c : ConjClasses G) :
    classes (liftRegular p v) c = if h : ¬ p ∣ orderOf (rep c) then v ⟨c,h⟩ else 0 := by
  let _ := Fintype.ofFinite (Regular p G)
  rw [liftRegular,extend_apply,map_sum,Finset.sum_apply]
  simp only [map_smul,classes_of,mk_rep,Pi.smul_apply,smul_eq_mul]
  split
  · next h =>
    rw [Finset.sum_eq_single_of_mem (⟨c,h⟩ : Regular p G) (Finset.mem_univ _)]
    · rw [basisVec_self,mul_one]
    · intro i _ hi
      rw [basisVec_ne (mt Subtype.ext (Ne.symm hi)),mul_zero]
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    rw [basisVec_ne (show c ≠ i.val by rintro rfl; exact h i.property),mul_zero]

omit hp [CharP k p] in
theorem regular_restore {a : k[G]} (ha : OnRegular p a) :
    classes (liftRegular p (fun i : Regular p G => classes a i.val)) = classes a := by
  ext c
  rw [regular_embed]
  split
  · rfl
  next h => exact (ha c (not_not.mp h)).symm

omit hp [CharP k p] in
theorem shift_restore (u : G) {a : k[Z u]} (ha : OnRegular p a) :
    shift u (liftRegular p (fun i : Regular p (Z u) => classes a i.val)) = shift u a := by
  have h := factors_classes (shift u) (shift_cyclic u)
    (liftRegular p (fun i : Regular p (Z u) => classes a i.val))
  rw [regular_restore ha,factors_classes _ (shift_cyclic u)] at h
  exact h.symm

omit hp [CharP k p] in
theorem table_regular {a : k[G]} (ha : OnRegular p a) :
    table p (fun i : Regular p G => classes a i.val) = traces a := by
  have h := factors_classes traces traces_cyclic
    (liftRegular p (fun i : Regular p G => classes a i.val))
  rw [regular_restore ha] at h
  exact h.symm.trans (factors_classes traces traces_cyclic a)

end AWC.Block
