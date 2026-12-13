module

public import Block.Mass

/-! # Weights selected by a central element -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
open MulAction
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}
    {Q R : PSub p G} {g : G}

omit [Finite G] in
theorem push_conj (he : Central E) (g : G) : push (MulAut.conj g).toMonoidHom E = E := by
  conv => rhs; rw [← he.conj g]
  clear he
  induction E using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add,ha,hb,mul_add,add_mul]
  | smul r a ha => rw [map_smul,ha,mul_smul_comm,smul_mul_assoc]
  | basis x => rw [push_of,← map_mul,← map_mul]; rfl

theorem transport_element (he : Central E) (e : g • Q = R) :
    push (Weight.transport e).toMonoidHom (atSubgroup Q.val E) = atSubgroup R.val E := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Surjective f := (MulAut.conj g).surjective
  have aux (A : Subgroup G) (h : A = R.val.comap f) :
      push (h.symm ▸ localComapEquiv f hf R.val : Local A ≃* Local R.val).toMonoidHom
        (atSubgroup A E) = atSubgroup R.val E := by
    subst A
    rw [atSubgroup_push]
    exact congrArg _ (push_conj he g)
  exact aux Q.val (Weight.comap_conj e)

def belongs (E : k[G]) (X : Weight.Pair p k G) : Prop :=
  Selected (atSubgroup X.1.val E) X.2.val

theorem belongs_iff (he : Central E) {X Y : Weight.Pair p k G}
    (h : Weight.Conjugate X Y) : belongs E X ↔ belongs E Y := by
  obtain ⟨g,e,heq⟩ := h
  unfold belongs
  rw [← heq]
  exact (selected_inflate (Weight.transport e).toMonoidHom (Weight.transport e).surjective
    (atSubgroup X.1.val E) Y.2.val).trans (by rw [transport_element he e])

def weightSelected (he : Central E) : Weight.Classes p k G → Prop :=
  Quotient.lift (belongs E) (fun _ _ h => propext (belongs_iff he h))

abbrev WeightClasses (p : ℕ) {k G : Type u} [Field k] [Group G] [Finite G]
    {E : k[G]} (he : Central E) := {X : Weight.Classes p k G // weightSelected he X}

abbrev Representatives (p : ℕ) {k G : Type u} [Field k] [Group G] [Finite G] (E : k[G]) :=
  Σ o : orbitRel.Quotient G (PSub p G),
    {X : ProjectiveClasses k (Local o.out.val) // Selected (atSubgroup o.out.val E) X.val}

def weightEquiv (he : Central E) : Representatives p E ≃ WeightClasses p he := by
  let P (X : WeightClass p k G) := Selected (atSubgroup X.1.out.val E) X.2.val
  let e : Representatives p E ≃ {X : WeightClass p k G // P X} :=
    ⟨fun X => ⟨⟨X.1,X.2.val⟩,X.2.property⟩, fun X => ⟨X.val.1,⟨X.val.2,X.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact e.trans ((Weight.orbitEquiv p k G).subtypeEquiv (fun _ => Iff.rfl))

theorem term_smul (he : Central E) (Q : PSub p G) (g : G) :
    term E (g • Q).val = term E Q.val := by
  apply congrArg₂ Nat.mul
  · rw [N,val_smul,← map_equiv_normalizer_eq,card_map_of_injective (MulAut.conj g).injective]
  · symm
    rw [projCount_push (Weight.transport (show g • Q = g • Q from rfl)),transport_element he]

theorem mass_eq_card (p : ℕ) (he : Central E) :
    mass p E = Nat.card G * Nat.card (WeightClasses p he) := by
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (orbitRel.Quotient G (PSub p G))
  rw [← Nat.card_congr (weightEquiv he)]
  unfold mass Representatives
  rw [Nat.card_sigma,Finset.mul_sum,orbit_sum (G := G) _ (term_smul he)]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : Nat.card (orbit G o.out) * Nat.card (N o.out.val) = Nat.card G := by
    rw [N,← stabilizer_eq,Nat.card_congr (orbitEquivQuotientStabilizer G o.out)]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm
  rw [term,← Nat.mul_assoc,h]
  rfl

theorem holds_iff_card (p : ℕ) (he : Central E) :
    Holds p E ↔ simpleCount E = Nat.card (WeightClasses p he) := by
  rw [Holds,mass_eq_card p he,Nat.mul_right_inj (Nat.card_pos (α := G)).ne']

theorem holds_iff_bijection (p : ℕ) (he : Central E) :
    Holds p E ↔ Nonempty ({X : SimpleClass k G // Selected E X} ≃ WeightClasses p he) := by
  rw [holds_iff_card p he,simpleCount,Finite.card_eq]

end AWC.Block
