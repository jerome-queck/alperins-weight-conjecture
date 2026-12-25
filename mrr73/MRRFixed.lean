import MRRLocal
noncomputable section
namespace AWC.Cyclic
open Subgroup Function MulAction Block MonoidAlgebra
open scoped Classical MonoidAlgebra
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ} {b : k[G]}

theorem block_map (hb : IsBlock b) (a : MulAut G) : IsBlock (push a.toMonoidHom b) := by
  let f := domCongr k k a
  change IsBlock (f b)
  refine ⟨push_central _ a.surjective hb.central,?_,?_,?_⟩
  · unfold IsIdempotentElem
    rw [← map_mul,hb.idempotent.eq]
  · exact (map_ne_zero_iff f f.injective).mpr hb.nonzero
  intro c hc hi he
  have h : Central (f.symm c) := by
    intro x
    apply f.injective
    rw [map_mul,map_mul,f.apply_symm_apply]
    exact hc _
  have h' : IsIdempotentElem (f.symm c) := by
    unfold IsIdempotentElem
    rw [← map_mul,hi.eq]
  have h'' : f.symm c * b = f.symm c := by
    apply f.injective
    rw [map_mul,f.apply_symm_apply,he]
  rcases hb.primitive _ h h' h'' with ht|ht
  · left; exact f.symm.injective (ht.trans (map_zero f.symm).symm)
  · right; exact f.symm.injective (ht.trans (f.symm_apply_apply b).symm)

variable [Finite G] [Fact p.Prime] [CharP k p] [IsAlgClosed k]

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
theorem weight_push (hb : IsBlock b) (a : MulAut G) (X : Weight.Classes p k G) :
    weightSelected hb.central (preWeight a X) ↔ weightSelected (block_map hb a).central X := by
  induction X using Quotient.inductionOn with
  | _ Y =>
    let f := a.toMonoidHom
    let l := localComapEquiv f a.surjective Y.1.val
    change Selected (atSubgroup (Y.1.val.comap f) b)
        (inflate l.toMonoidHom l.surjective Y.2.val) ↔
      Selected (atSubgroup Y.1.val (push f b)) Y.2.val
    refine (selected_inflate l.toMonoidHom l.surjective _ _).trans ?_
    exact iff_of_eq (congrArg (fun t => Selected t Y.2.val) (atSubgroup_push f a.surjective Y.1.val b))

namespace Over
variable (e : Over G H A)
def SFix (b : k[G]) :=
  letI := simpleAction (k := k) e.conj
  {x : SimpleClass k G // Selected b x ∧ e.Full x}
def WFix (p : ℕ) (hc : Central b) :=
  letI := weightAction (k := k) (p := p) e.conj
  {x : WeightClasses p hc // e.Full x.val}

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
theorem weight_inner (x : Weight.Classes p k G) (g : G) :
    letI := weightAction (k := k) (p := p) e.conj
    e.inc g • x = x := by
  change preWeight (e.conj (e.inc g)⁻¹) x = x
  rw [← map_inv,e.conj_inc,preWeight_inner]

variable [Finite H] [Finite A] [IsCyclic A]
theorem fixed_count (hp : ¬ p ∣ Nat.card A) (sur : Surjective e.proj) (hb : IsBlock b) :
    Nat.card (e.SFix b) = Nat.card (e.WFix p hb.central) := by
  let := simpleAction (k := k) e.conj
  let := weightAction (k := k) (p := p) e.conj
  by_cases stable : ∀ h, push (e.conj h).toMonoidHom b = b
  · let := selectedSimpleAction e.conj stable
    let := selectedWeightAction (p := p) e.conj hb.central stable
    obtain ⟨f,hf⟩ := e.equivariant sur hp hb.central hb.idempotent stable
    let g : {x : {X : SimpleClass k G // Selected b X} // e.Full x.val} ≃ e.SFix b :=
      ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩,fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,
        fun _ => rfl,fun _ => rfl⟩
    apply Nat.card_congr
    refine g.symm.trans (f.subtypeEquiv fun x => ?_)
    rw [e.full_iff sur _ (e.simple_inner _),e.full_iff sur _ (e.weight_inner _)]
    exact forall_congr' fun h => by
      change (h • x).val = x.val ↔ (h • f x).val = (f x).val
      rw [← Subtype.ext_iff,← Subtype.ext_iff,← hf,f.injective.eq_iff]
  have xs : IsEmpty (e.SFix b) := by
    refine ⟨fun x => stable fun h => ?_⟩
    have ht := (e.full_iff sur _ (e.simple_inner _)).mp x.property.2 h⁻¹
    change simplePull (e.conj h⁻¹⁻¹) x.val = x.val at ht
    rw [inv_inv] at ht
    exact (simple_unique_block x.val).unique
      ⟨block_map hb _,(selected_inflate _ (e.conj h).surjective b x.val).mp
        (ht.symm ▸ x.property.1 : Selected b (simplePull (e.conj h) x.val))⟩ ⟨hb,x.property.1⟩
  have ys : IsEmpty (e.WFix p hb.central) := by
    refine ⟨fun y => stable fun h => ?_⟩
    have ht := (e.full_iff sur _ (e.weight_inner _)).mp y.property h⁻¹
    change preWeight (e.conj h⁻¹⁻¹) y.val.val = y.val.val at ht
    rw [inv_inv] at ht
    have hy := y.val.property
    have hz := (weight_push hb (e.conj h) y.val.val).mp (by rw [ht]; exact hy)
    generalize y.val.val = w at hy hz
    induction w using Quotient.inductionOn with
    | _ W => exact (weight_unique_block W).unique ⟨block_map hb _,hz⟩ ⟨hb,hy⟩
  simp
end Over
end AWC.Cyclic
