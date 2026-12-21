-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Shift

/-!
# Regular support of an idempotent times a regular class
-/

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
  refine cyclic_power_zero hs (classCoord c) (classCoord_cyclic c) ?_ a
  intro x hx
  change classes (of k G x) c = 0
  rw [classes_of]
  exact basisVec_ne fun h => hx ((order_congr ((mk_rep c).trans h)) ▸ hc)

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

/-! ## Block scalars on all p-sections -/

def slice (c : PClass p G) : (ConjClasses G → k) →ₗ[k] (Regular p (Z c.u) → k) :=
  LinearMap.funLeft k k (fun i => label ⟨c,i⟩)

omit hp [CharP k p] in
theorem slice_shift_self (c : PClass p G) (v : Regular p (Z c.u) → k)
    (h : Injective (label (p:=p) (G:=G))) :
    slice c (shift c.u (liftRegular p v)) = v := by
  have ht : (slice c).comp ((shift c.u).comp (liftRegular p)) =
      (LinearMap.id : (Regular p (Z c.u) → k) →ₗ[k] _) := by
    apply pi_ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,shift_regular]
    ext j
    change basisVec k (label ⟨c,i⟩) (label ⟨c,j⟩) = basisVec k i j
    by_cases e : j = i
    · rw [e,basisVec_self,basisVec_self]
    · rw [basisVec_ne (show label ⟨c,j⟩ ≠ label ⟨c,i⟩ by
        intro he
        have := h he
        cases this
        contradiction),basisVec_ne e]
  exact LinearMap.congr_fun ht v

omit hp [CharP k p] in
theorem slice_shift_other {d c : PClass p G} (hcd : c ≠ d) (v : Regular p (Z c.u) → k)
    (h : Injective (label (p:=p) (G:=G))) :
    slice d (shift c.u (liftRegular p v)) = 0 := by
  have ht : (slice d).comp ((shift c.u).comp (liftRegular p)) =
      (0 : (Regular p (Z c.u) → k) →ₗ[k] _) := by
    apply pi_ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,shift_regular]
    ext j
    exact basisVec_ne (show label ⟨d,j⟩ ≠ label ⟨c,i⟩ from
      fun he => hcd (congrArg Sigma.fst (h he.symm)))
  exact LinearMap.congr_fun ht v

abbrev CharacterIndex (p : ℕ) (k G : Type u) [Field k] [Group G] :=
  Σ c : PClass p G, SimpleClass k (Z c.u)

def hits (E : k[G]) (i : CharacterIndex p k G) : Prop :=
  Selected (cut (Z i.1.u) E) i.2

variable [IsAlgClosed k]

def diagonal (p : ℕ) [Fact p.Prime] [CharP k p] :
    (ConjClasses G → k) ≃ₗ[k] (CharacterIndex p k G → k) :=
  (LinearEquiv.funCongrLeft k k (sectionEquiv p G)).trans
    ((LinearEquiv.piCurry k (fun (c : PClass p G) (_ : Regular p (Z c.u)) => k)).trans
      ((LinearEquiv.piCongrRight fun c : PClass p G =>
        traceEquiv (k:=k) (G:=Z c.u) p).trans
        (LinearEquiv.piCurry k (fun (c : PClass p G) (_ : SimpleClass k (Z c.u)) => k)).symm))

theorem diagonal_apply (v : ConjClasses G → k) (c : PClass p G) (X : SimpleClass k (Z c.u)) :
    diagonal p v ⟨c,X⟩ = table p (slice c v) X := rfl

theorem diagonal_shift (c : PClass p G) (X : SimpleClass k (Z c.u))
    {a : k[Z c.u]} (ha : OnRegular p a) :
    diagonal p (shift c.u a) ⟨c,X⟩ = traces a X := by
  rw [diagonal_apply,← shift_restore c.u ha,slice_shift_self _ _ label_injective,table_regular ha]

theorem diagonal_other {c d : PClass p G} (hcd : c ≠ d) (X : SimpleClass k (Z d.u))
    {a : k[Z c.u]} (ha : OnRegular p a) :
    diagonal p (shift c.u a) ⟨d,X⟩ = 0 := by
  rw [diagonal_apply,← shift_restore c.u ha,slice_shift_other hcd _ label_injective,map_zero]
  rfl

omit hp [CharP k p] in
theorem traces_mul (he : Central E) (hi : IsIdempotentElem E) (a : k[G]) (X : SimpleClass k G) :
    traces (E*a) X = if Selected E X then traces a X else 0 := by
  rw [traces_apply,map_mul (act X)]
  split
  · next h =>
    rw [show act X E = 1 from h,one_mul]
    rfl
  next h => rw [(selected_or_zero he hi X).resolve_left h,zero_mul,map_zero]

theorem diagonal_basis (he : Central E) (hi : IsIdempotentElem E) (j : ConjClasses G)
    (i : CharacterIndex p k G) :
    diagonal p (classOp E (basisVec k j)) i =
      if hits E i then diagonal p (basisVec k j) i else 0 := by
  obtain ⟨⟨c,t⟩,rfl⟩ := label_surjective (p := p) j
  rw [← shift_regular,section_action c.property he,liftRegular,extend_basisVec]
  have hc := cut_central (Z c.u) he
  have hd := cut_Z_idem c.property he hi
  have hr := regular_idempotent hc hd _ t.property
  have hr' : OnRegular p (of k (Z c.u) (rep t.val)) := by
    simpa only [one_mul] using regular_idempotent (k:=k) central_one
      (show IsIdempotentElem (1 : k[Z c.u]) from one_mul _) _ t.property
  obtain ⟨d,X⟩ := i
  by_cases h : c = d
  · subst d
    rw [diagonal_shift _ _ hr,diagonal_shift _ _ hr',traces_mul hc hd]
    rfl
  rw [diagonal_other h _ hr,diagonal_other h _ hr',ite_self]

theorem diagonal_action (he : Central E) (hi : IsIdempotentElem E)
    (v : ConjClasses G → k) (i : CharacterIndex p k G) :
    diagonal p (classOp E v) i = if hits E i then diagonal p v i else 0 := by
  let F := (LinearMap.proj i).comp (diagonal (k:=k) (G:=G) p).toLinearMap
  have hf : F.comp (classOp E) = if hits E i then F else 0 := by
    apply pi_ext
    intro j
    have h := diagonal_basis he hi j i
    split
    · next ht => rw [ite_eq_left ht] at h; exact h
    next ht => rw [ite_eq_right ht] at h; exact h
  change F.comp (classOp E) v = _
  rw [hf]
  split <;> rfl

end AWC.Block
