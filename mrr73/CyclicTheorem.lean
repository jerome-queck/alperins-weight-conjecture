import CyclicEquivariance
import Mathlib.GroupTheory.SemidirectProduct
noncomputable section
namespace AWC.Cyclic
open Subgroup MulAction Function Block SemidirectProduct
open scoped MonoidAlgebra
universe u
variable {p : ℕ} {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable [Finite G] [Finite H] [Finite A] [Fact p.Prime] [CharP k p] [IsAlgClosed k]

/-- Nonsplit normal inclusion. The ambient action factors through the cyclic quotient. -/
theorem normal_equivariant (N : Subgroup H) [N.Normal] [IsCyclic (H ⧸ N)]
    (hp : ¬ p ∣ Nat.card (H ⧸ N)) {b : k[N]} (hc : Central b) (hi : IsIdempotentElem b)
    (stable : ∀ h : H, push (MulAut.conjNormal (H := N) h).toMonoidHom b = b) :
    letI := selectedSimpleAction MulAut.conjNormal stable
    letI := selectedWeightAction (p := p) MulAut.conjNormal hc stable
    ∃ f : {x : SimpleClass k N // Selected b x} ≃ WeightClasses p hc,
      ∀ (h : H) x, f (h • x) = h • f x := by
  let e : Over N H (H ⧸ N) := ⟨N.subtype,N.subtype_injective,QuotientGroup.mk' N,
    by rw [N.range_subtype,QuotientGroup.ker_mk']⟩
  have he : e.conj = MulAut.conjNormal := by
    ext h x
    exact e.conj_spec h x
  have hs : ∀ h, push (e.conj h).toMonoidHom b = b := by rw [he]; exact stable
  have t := e.equivariant (QuotientGroup.mk'_surjective N) hp hc hi hs
  revert t
  generalize e.conj = α at he hs ⊢
  intro t
  subst α
  exact t

/-- Cyclic automorphism action, with no coprimality condition on the group order. -/
theorem action_equivariant [IsCyclic A] (α : A →* MulAut G)
    (hp : ¬ p ∣ Nat.card A) {b : k[G]} (hc : Central b) (hi : IsIdempotentElem b)
    (stable : ∀ a, push (α a).toMonoidHom b = b) :
    letI := selectedSimpleAction α stable
    letI := selectedWeightAction (p := p) α hc stable
    ∃ f : {x : SimpleClass k G // Selected b x} ≃ WeightClasses p hc,
      ∀ (a : A) x, f (a • x) = a • f x := by
  let e : Over G (G ⋊[α] A) A :=
    ⟨inl,inl_injective,rightHom,range_inl_eq_ker_rightHom⟩
  have ha (a : A) : e.conj (inr a) = α a := by
    ext g
    apply e.inj
    rw [e.conj_spec,← map_inv]
    exact (inl_aut a g).symm
  have hs : ∀ h, push (e.conj h).toMonoidHom b = b := by
    rintro ⟨g,a⟩
    rw [mk_eq_inl_mul_inr,map_mul,ha,show (inl g : G ⋊[α] A) = e.inc g from rfl,e.conj_inc]
    change push ((MulAut.conj g).toMonoidHom.comp (α a).toMonoidHom) b = b
    rw [← push_comp,stable,push_conj hc]
  let _ : Finite (G ⋊[α] A) := Finite.of_injective (fun h => (h.left,h.right)) (by
    rintro ⟨g,a⟩ ⟨g2,a2⟩ h; simp only [Prod.mk.injEq] at h; exact congrArg₂ _ h.1 h.2)
  obtain ⟨f,hf⟩ := e.equivariant rightHom_surjective hp hc hi hs
  let := selectedSimpleAction α stable
  let := selectedWeightAction (p := p) α hc stable
  refine ⟨f,fun a x => ?_⟩
  have t := hf (inr a) x
  let := selectedSimpleAction e.conj hs
  let := selectedWeightAction (p := p) e.conj hc hs
  have tx : (inr a : G ⋊[α] A) • x = a • x := by
    apply Subtype.ext
    change simplePull (e.conj (inr a)⁻¹) _ = simplePull (α a⁻¹) _
    rw [← map_inv,ha]
  rw [tx] at t
  refine t.trans (Subtype.ext ?_)
  change preWeight (e.conj (inr a)⁻¹) _ = preWeight (α a⁻¹) _
  rw [← map_inv,ha]
end AWC.Cyclic
#print axioms AWC.Cyclic.normal_equivariant
#print axioms AWC.Cyclic.action_equivariant
