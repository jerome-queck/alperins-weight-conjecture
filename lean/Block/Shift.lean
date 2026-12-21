-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Projection

/-! # The regular part of a p-section -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

/-! ## Conjugacy classes by p-section -/

section
variable {p : ℕ} {G : Type u} [Group G]

abbrev Z (u : G) := centralizer ({u} : Set G)

theorem C_zpowers (u : G) : C (zpowers u) = Z u := by
  rw [C,zpowers_eq_closure,centralizer_closure]

theorem commutes (u : G) (x : Z u) : Commute u x.val :=
  (mem_centralizer_singleton_iff.mp x.property).symm

abbrev PClass (p : ℕ) (G : Type u) [Group G] := {c : ConjClasses G // PElem p (rep c)}
abbrev PClass.u (c : PClass p G) := rep c.val

def pClassMk (x : G) (h : PElem p x) : PClass p G :=
  ⟨ConjClasses.mk x,(pelem_congr (mk_rep (ConjClasses.mk x))).mpr h⟩

abbrev SectionIndex (p : ℕ) (G : Type u) [Group G] :=
  Σ c : PClass p G, Regular p (Z c.u)

def label (i : SectionIndex p G) : ConjClasses G :=
  ConjClasses.mk (i.1.u * (rep i.2.val).val)

variable [hp : Fact p.Prime]

theorem group_zpowers {u : G} (hu : PElem p u) : IsPGroup p (zpowers u) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hn)
  exact IsPGroup.of_card ((Nat.card_zpowers _).trans hm)

open TauCeti

omit hp in
private theorem section_label (c : PClass p G) (i : Regular p (Z c.u)) :
    label ⟨c,i⟩ = centralizerConjClassesMul c.u i.val := by
  rw [label, (commutes c.u (rep i.val)).eq, ← centralizerConjClassesMul_mk, mk_rep]

variable [Finite G]

private theorem section_bij (c : PClass p G) :
    Set.BijOn (centralizerConjClassesMul c.u) (pRegularConjClasses p (Z c.u))
      {D | ∃ g, ConjClasses.mk g = D ∧ g ∈ pSection p c.u} := by
  obtain ⟨k, hk⟩ := (group_zpowers c.property).exists_card_eq
  rw [Nat.card_zpowers] at hk
  exact bijOn_centralizerConjClassesMul hp.out hk isMulTorsion_of_finite

private theorem section_part (c : PClass p G) (i : Regular p (Z c.u)) :
    ConjClasses.mk (pPart p (rep (label ⟨c,i⟩))) = c.val := by
  rw [section_label]
  obtain ⟨g,hg,hs⟩ := (section_bij c).mapsTo ((regular_iff i.val).mpr i.property)
  have h := mem_pSection_of_isConj hs
    (ConjClasses.mk_eq_mk_iff_isConj.mp (hg.trans (mk_rep _).symm))
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (mem_pSection.mp h)).trans (mk_rep _)

theorem label_injective : Injective (label (p := p) (G := G)) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  have hc : c = d := Subtype.ext (by rw [← section_part c i, h, section_part])
  subst d
  rw [section_label,section_label] at h
  have hi : i = j := Subtype.ext ((section_bij c).injOn
    ((regular_iff _).mpr i.property) ((regular_iff _).mpr j.property) h)
  rw [hi]

theorem label_surjective : Surjective (label (p := p) (G := G)) := by
  intro C
  let c := pClassMk (pPart p (rep C)) ⟨_,orderOf_dvd_iff_pow_eq_one.mp (orderOf_pPart p _).dvd⟩
  have h : rep C ∈ pSection p c.u :=
    mem_pSection.mpr (ConjClasses.mk_eq_mk_iff_isConj.mp (mk_rep c.val).symm)
  obtain ⟨j,hj,e⟩ := (section_bij c).surjOn (show ∃ g, ConjClasses.mk g = C ∧ g ∈ pSection p c.u from
    ⟨_,mk_rep _,h⟩)
  exact ⟨⟨c,⟨j,(regular_iff j).mp hj⟩⟩,(section_label c _).trans e⟩

def sectionEquiv (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] :
    SectionIndex p G ≃ ConjClasses G :=
  Equiv.ofBijective label ⟨label_injective,label_surjective⟩

end

/-! ## From a p-section to regular classes in a centralizer -/

variable {p : ℕ} {k G : Type u} [Field k] [Group G]
    {P H : Subgroup G} {u x : G} {E : k[G]}

theorem push_cut (H : Subgroup G) (a : k[G]) (x : G) :
    (push H.subtype (cut H a)).coeff x = if x ∈ H then a.coeff x else 0 := by
  change Finsupp.mapDomain H.subtype (cut H a).coeff x = _
  split
  next hx =>
    exact (Finsupp.mapDomain_apply_of_injective H.subtype_injective _ ⟨x,hx⟩).trans
      (cut_coeff H a ⟨x,hx⟩)
  next hx =>
    exact Finsupp.mapDomain_of_notMem_range _ x (by
      rintro ⟨y, rfl⟩
      exact hx y.property)

theorem push_cut_Z (u : G) (a : k[G]) :
    push (Z u).subtype (cut (Z u) a) = project (zpowers u) a := by
  ext x
  rw [push_cut,project_coeff,C_zpowers]

theorem cut_mark_Z (u : G) (a : k[G]) :
    cut (Z u) a = mark (zpowers u) (Z u) a := by
  ext x
  rw [cut_coeff,mark_coeff,C_zpowers,ite_eq_left x.property]

theorem push_commutes {g : G} (hg : g ∈ C H) (a : k[H]) :
    Commute (of k G g) (push H.subtype a) := by
  change _ * _ = _ * _
  induction a using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add,mul_add,add_mul,ha,hb]
  | smul r a ha => rw [map_smul,mul_smul_comm,smul_mul_assoc,ha]
  | of x => rw [push_of,← map_mul,← map_mul]; exact congrArg _ (hg x.val x.property).symm

variable [Finite G]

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
