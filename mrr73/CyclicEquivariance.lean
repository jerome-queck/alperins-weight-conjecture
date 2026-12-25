import CyclicCounting
import CyclicCentral
import CyclicDescent
import CyclicRestrict

noncomputable section
namespace AWC.Cyclic
open Subgroup MulAction Function Block
open scoped MonoidAlgebra
universe u
variable {p : ℕ} {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]

theorem Over.subtype_image (e : Over G H A) (D : Subgroup A)
    {X : Type*} {P : X → Prop} [MulAction H (Subtype P)] [MulAction (D.comap e.proj) X]
    (x : Subtype P) (h : ∀ a : D.comap e.proj, (a.val • x).val = a • x.val) :
    ((stabilizer H x).map e.proj ⊓ D : Subgroup A) =
      (stabilizer (D.comap e.proj) x.val).map (e.restrict D).proj := by
  rw [← e.restrict_stabilizer_map D x]
  apply congrArg (Subgroup.map _)
  ext a
  change a.val • x = x ↔ a • x.val = x.val
  rw [← h,Subtype.ext_iff]

variable [Finite G] [Finite H] [Finite A] [IsCyclic A] [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem Over.equivariant (e : Over G H A) (surj : Surjective e.proj)
    (hp : ¬ p ∣ Nat.card A) {b : k[G]} (hc : Central b) (hi : IsIdempotentElem b)
    (stable : ∀ h, push (e.conj h).toMonoidHom b = b) :
    letI := selectedSimpleAction e.conj stable
    letI := selectedWeightAction (p := p) e.conj hc stable
    ∃ f : {x : SimpleClass k G // Selected b x} ≃ WeightClasses p hc,
      ∀ (h : H) x, f (h • x) = h • f x := by
  let := selectedSimpleAction e.conj stable
  let := selectedWeightAction (p := p) e.conj hc stable
  refine e.equivariant_of_total_stabilizer_squares surj (fun g x => Subtype.ext
    (e.simple_inner x.val g)) (fun g y => Subtype.ext ?_) ?_
  · change preWeight (e.conj (e.inc g)⁻¹) y.val = y.val
    rw [← map_inv,e.conj_inc,preWeight_inner]
  intro D
  let := simpleAction (k := k) (e.restrict D).conj
  let := weightAction (k := k) (p := p) (e.restrict D).conj
  have hd := (e.restrict D).central_push (b := b) (fun a => by rw [e.restrict_conj,stable])
  refine Eq.trans ?_ (((e.restrict D).moment hp hc hi hd).trans ?_)
  · refine total_congr (Equiv.refl _) _ _ fun x => ?_
    refine congrArg (fun S : Subgroup A => Nat.card S ^ 2) (e.subtype_image D x ?_)
    intro a
    change simplePull (e.conj a.val⁻¹) x.val = simplePull ((e.restrict D).conj a⁻¹) x.val
    rw [e.restrict_conj]; rfl
  · symm
    refine total_congr (Equiv.refl _) _ _ fun x => ?_
    refine congrArg (fun S : Subgroup A => Nat.card S ^ 2) (e.subtype_image D x ?_)
    intro a
    change preWeight (e.conj a.val⁻¹) x.val = preWeight ((e.restrict D).conj a⁻¹) x.val
    rw [e.restrict_conj]; rfl
end AWC.Cyclic
#print axioms AWC.Cyclic.Over.equivariant
