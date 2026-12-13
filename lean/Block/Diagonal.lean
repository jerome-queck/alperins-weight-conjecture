module

public import Block.Regular

/-! # Block scalars on all p-sections -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [CharP k p]
    [Group G] [Finite G] {E : k[G]}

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
