import CyclicCard
import CyclicOrbit
import CyclicMass
import CyclicInertia
import Block.Theorem
noncomputable section
namespace AWC.Cyclic.Over
open Subgroup MulAction Function Block
open scoped Classical MonoidAlgebra
universe u
variable {p : ℕ} {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] [Finite G]
  [Finite H] [Finite A] [IsCyclic A] [Fact p.Prime] [CharP k p] [IsAlgClosed k]
variable (e : Over G H A) {b : k[G]}

omit [Finite G] [Finite H] [Finite A] [IsCyclic A] [IsAlgClosed k] in
theorem simple_inner (x : SimpleClass k G) (g : G) :
    letI := simpleAction (k := k) e.conj
    e.inc g • x = x := by
  change simplePull (e.conj (e.inc g)⁻¹) x = x
  rw [← map_inv,e.conj_inc,simplePull_inner]

def pack (b : k[G]) :
    {x : SimpleClass k G // x ∈ ProjectiveClasses k G ∧ Selected b x} ≃
      {x : ProjectiveClasses k G // Selected b x.val} where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem proj_count (hp : ¬ p ∣ Nat.card A) (hc : Central b) (hd : Central (push e.inc b)) :
    letI := simpleAction (k := k) e.conj
    Nat.card H * projCount (push e.inc b) =
      Nat.card G * total (fun x : {X : ProjectiveClasses k G // Selected b X.val} =>
        e.inertiaSize x.val.val ^ 2) := by
  let := simpleAction (k := k) e.conj
  rw [projCount,← Nat.card_congr (pack _)]
  refine (e.double_count e.simple_inner e.Above
    (fun x => x ∈ ProjectiveClasses k G ∧ Selected b x) _
    (fun _ _ h => and_congr (e.projective hp h) (e.selection h hc hd))
    (e.card_above hp) (e.above_iff_mem_orbit)).trans ?_
  exact congrArg _ (total_congr (pack b) _ _ (fun _ => rfl))

theorem local_count (hp : ¬ p ∣ Nat.card A) (hc : Central b) (hd : Central (push e.inc b))
    (Q : PSub p G) :
    letI := weightAction (k := k) (p := p) e.conj
    term (push e.inc b) ((e.subgroups hp) Q).val =
      weightedTerm b (fun w : Weight.Classes p k G => e.inertiaSize w ^ 2) Q := by
  let := weightAction (k := k) (p := p) e.conj
  have ht := (e.localOver Q.val).proj_count hp (atSubgroup_central Q.property hc)
    (by rw [show (e.localOver Q.val).inc = e.onLocal Q.val from rfl,e.local_push]
        exact atSubgroup_central (Q.property.map e.inc) hd)
  rw [show (e.localOver Q.val).inc = e.onLocal Q.val from rfl,e.local_push] at ht
  change term (push e.inc b) (Q.val.map e.inc) = _
  rw [term,weightedTerm,normalizer_card,normalizer_card,card_map_of_injective e.inj,
    Nat.mul_right_comm,ht,Nat.mul_right_comm (Nat.card (Local Q.val)) (Nat.card Q.val)]
  refine congrArg (· * Nat.card Q.val) (congrArg (Nat.card (Local Q.val) * ·) ?_)
  refine total_congr (Equiv.refl (Fibre b Q)) _ _ fun x => ?_
  exact congrArg (fun S : Subgroup A => Nat.card S ^ 2) (e.local_stabilizer_image Q x.val)

theorem moment (hp : ¬ p ∣ Nat.card A) (hc : Central b) (hi : IsIdempotentElem b)
    (hd : Central (push e.inc b)) :
    letI := simpleAction (k := k) e.conj
    letI := weightAction (k := k) (p := p) e.conj
    total (fun x : {X : SimpleClass k G // Selected b X} => e.inertiaSize x.val ^ 2) =
      total (fun w : WeightClasses p hc => e.inertiaSize w.val ^ 2) := by
  let := simpleAction (k := k) e.conj
  let := weightAction (k := k) (p := p) e.conj
  have hm := (Block.holds_iff_card p hd).mpr (central_idempotent_weight_card p k H _ hd
    (by unfold IsIdempotentElem; rw [← map_mul,hi.eq]))
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G))
  rw [← e.double_count e.simple_inner e.Above (Selected b) (Selected (push e.inc b))
    (fun _ _ h => e.selection h hc hd) (e.card_above hp) e.above_iff_mem_orbit]
  refine Eq.trans hm ?_
  let w := fun x : Weight.Classes p k G => e.inertiaSize x ^ 2
  exact (total_congr (e.subgroups hp) (weightedTerm b w)
    (fun Q => term (push e.inc b) Q.val) (fun Q => (e.local_count hp hc hd Q).symm)).symm.trans
    (weighted_mass hc w)
end AWC.Cyclic.Over
