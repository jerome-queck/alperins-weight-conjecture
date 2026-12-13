module

public import Block.Invariant
public import Block.Sections
public import AWC.Brauer
public import AWC.Cocenter

/-! # From a p-section to regular classes in a centralizer -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {u x : G} {E : k[G]}

theorem push_cut (H : Subgroup G) (a : k[G]) (x : G) :
    (push H.subtype (cut H a)).coeff x = if x ∈ H then a.coeff x else 0 := by
  induction a using on_basis with
  | z => simp
  | add a b ha hb =>
    rw [map_add,map_add,coeff_add,Finsupp.add_apply,ha,hb,coeff_add,Finsupp.add_apply]
    split <;> simp
  | smul r a ha =>
    rw [map_smul,map_smul,coeff_smul,Finsupp.smul_apply,ha,coeff_smul,Finsupp.smul_apply]
    split <;> simp
  | basis y =>
    by_cases hy : y ∈ H
    · rw [cut_of_mem _ hy,push_of]
      change (of k G y).coeff x = _
      split
      · rfl
      next hx =>
        rw [of_apply,coeff_single,Finsupp.single_apply,ite_eq_right]
        rintro rfl
        contradiction
    · rw [cut_of_out _ hy,map_zero]
      change (0 : k) = _
      split
      · rw [of_apply,coeff_single,Finsupp.single_apply,ite_eq_right]
        rintro rfl
        contradiction
      rfl

theorem push_cut_Z (u : G) (a : k[G]) :
    push (Z u).subtype (cut (Z u) a) = project (zpowers u) a := by
  ext x
  rw [push_cut,project_coeff,C_zpowers]

theorem cut_mark_Z (u : G) (a : k[G]) :
    cut (Z u) a = mark (zpowers u) (Z u) a := by
  ext x
  rw [cut_coeff,mark_coeff,C_zpowers,ite_eq_left x.property]

omit [Finite G] in
theorem push_commutes {g : G} (hg : g ∈ C H) (a : k[H]) :
    Commute (of k G g) (push H.subtype a) := by
  change _ * _ = _ * _
  induction a using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add,mul_add,add_mul,ha,hb]
  | smul r a ha => rw [map_smul,mul_smul_comm,smul_mul_assoc,ha]
  | basis x => rw [push_of,← map_mul,← map_mul]; exact congrArg _ (hg x.val x.property).symm

def shift (u : G) : k[Z u] →ₗ[k] (ConjClasses G → k) :=
  classes.comp ((LinearMap.mulLeft k (of k G u)).comp (push (Z u).subtype).toLinearMap)

theorem shift_apply (u : G) (a : k[Z u]) :
    shift u a = classes (of k G u * push (Z u).subtype a) := rfl

theorem shift_cyclic (u : G) (a b : k[Z u]) : shift u (a*b) = shift u (b*a) := by
  have hc : u ∈ C (Z u) := fun _ hx => (mem_centralizer_singleton_iff.mp hx).eq
  rw [shift_apply,shift_apply,map_mul (push _),map_mul (push _),← mul_assoc,
    (push_commutes hc a).eq,mul_assoc,classes_cyclic,mul_assoc]

theorem shift_regular (c : PClass p G) (i : Regular p (Z c.u)) :
    shift c.u (liftRegular p (basisVec k i)) = basisVec k (label ⟨c,i⟩) := by
  rw [shift_apply,liftRegular,extend_basisVec,push_of,← map_mul,classes_of]
  rfl

variable [hp : Fact p.Prime] [CharP k p]

theorem cut_Z_idem (hu : PElem p u) (he : Central E) (hi : IsIdempotentElem E) :
    IsIdempotentElem (cut (Z u) E) := by
  rw [cut_mark_Z]
  exact mark_idem (group_zpowers hu) (C_zpowers u).le he hi

theorem section_action (hu : PElem p u) (he : Central E) (a : k[Z u]) :
    classOp E (shift u a) = shift u (cut (Z u) E * a) := by
  let b := of k G u * push (Z u).subtype a
  let F := (classes (R := k)).comp (LinearMap.mulRight k b)
  have hf (g : G) (hg : g ∈ zpowers u) (x : G) :
      F (of k G (g*x*g⁻¹)) = F (of k G x) := by
    obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hg
    have hc : u^m ∈ C (Z u) := fun _ hy =>
      ((mem_centralizer_singleton_iff.mp hy).zpow_right m).eq
    have hm : Commute (of k G (u^m)) b :=
      (((Commute.refl u).zpow_left m).map (of k G)).mul_right (push_commutes hc _)
    change classes (of k G _ * b) = classes (of k G x * b)
    rw [map_mul (of k G),map_mul (of k G),mul_assoc,mul_assoc,classes_cyclic,
      mul_assoc,mul_assoc,← hm.eq,← mul_assoc (of k G (u^m)⁻¹),← map_mul (of k G),
      inv_mul_cancel,map_one,one_mul]
  have h := invariant_project (group_zpowers hu) he F hf
  rw [← push_cut_Z] at h
  change classes (E*b) = classes (push (Z u).subtype (cut (Z u) E) * b) at h
  have hc : u ∈ C (Z u) := fun _ hx => (mem_centralizer_singleton_iff.mp hx).eq
  rw [shift_apply,classOp_of he,show of k G u * _ = b from rfl,h,shift_apply,map_mul (push _)]
  unfold b
  rw [← mul_assoc,← (push_commutes hc _).eq,mul_assoc]

end AWC.Block
