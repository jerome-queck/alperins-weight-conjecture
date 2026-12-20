-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Double
public import AWC.Transfer

/-! # Allowed labels at a point of a quadratic cover -/

@[expose] public section
noncomputable section
namespace AWC.Sheets

section
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open scoped Classical
open Side Double

def flag (m : Prop) : ℕ := if m then 1 else 0

/-- A marked point tests membership in L. At every other point inertia is trivial. -/
def allowed (L : G → Prop) (m : Prop) (a : G) : Prop := if m then L a else a = 1

def ConjInvariant (L : G → Prop) : Prop := ∀ c x, L (c*x*c⁻¹) ↔ L x

theorem ConjInvariant.allowed_conj {L : G → Prop} (h : ConjInvariant L) (m : Prop) (c x : G) :
    allowed L m (c*x*c⁻¹) ↔ allowed L m x := by
  by_cases hm : m
  · simpa [allowed, hm] using h c x
  simp [allowed, hm, mul_inv_eq_one]

theorem order_invariant (P : ℕ → Prop) : ConjInvariant (G := G) (fun x => P (orderOf x)) := by
  intro c x
  have he : orderOf (c*x*c⁻¹) = orderOf x :=
    orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x
  exact iff_of_eq (congrArg P he)

inductive Profile where
  | split (a b : Prop)
  | ramified (m : Prop)

namespace Profile

def side : Profile → Side
  | split _ _ => plain
  | ramified _ => cross

def left : Profile → ℕ
  | split a _ => flag a
  | ramified m => flag m

def right : Profile → ℕ
  | split _ b => flag b
  | ramified _ => 0

def marks (d : Profile) := d.left + d.right

def turns (d : Profile) := flag (d.side = cross)

def allows (L : G → Prop) (d : Profile) (x : Double G) : Prop :=
  x.s = d.side ∧ match d with
  | split a b => allowed L a x.l ∧ allowed L b x.r
  | ramified m => allowed L m (x.l * x.r)

end Profile

abbrev Label (L : G → Prop) (d : Profile) := {x : Double G // d.allows L x}
abbrev Letter (L : G → Prop) (m : Prop) := {a : G // allowed L m a}

def splitLabel (L : G → Prop) (a b : Prop) :
    Letter L a × Letter L b ≃ Label L (.split a b) where
  toFun x := ⟨⟨x.1,x.2,plain⟩,rfl,x.1.property,x.2.property⟩
  invFun y := (⟨y.val.l,y.property.2.1⟩,⟨y.val.r,y.property.2.2⟩)
  left_inv _ := rfl
  right_inv y := Subtype.ext (Double.ext rfl rfl y.property.1.symm)

def turnLabel (L : G → Prop) (m : Prop) :
    Letter L m × G ≃ Label L (.ramified m) where
  toFun x := ⟨⟨x.1.val*x.2,x.2⁻¹,cross⟩,rfl,by
    change allowed L m (x.1.val*x.2*x.2⁻¹)
    rw [mul_inv_cancel_right]
    exact x.1.property⟩
  invFun y := (⟨y.val.l*y.val.r,y.property.2⟩,y.val.r⁻¹)
  left_inv x := Prod.ext (Subtype.ext (mul_inv_cancel_right _ _)) (inv_inv _)
  right_inv y := Subtype.ext (Double.ext (mul_inv_cancel_right _ _) (inv_inv _) y.property.1.symm)

end

/-! ## Class functions and exchange of the two sheets -/

open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open Side Double
universe u
variable {G : Type u} {R : Type*} [Group G] [CommRing R] {d : R[G]} {L : G → Prop}

def value (d : R[G]) (m : Prop) (x : G) : R := if m then d.coeff x else 1

theorem value_conj (hc : Central d) (m : Prop) (x a : G) :
    value d m (x*a*x⁻¹) = value d m a := by
  rw [value,value,← hc.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨x,rfl⟩) : ConjClasses.mk a = ConjClasses.mk (x*a*x⁻¹))]

abbrev embed (d : R[G]) (f : G →* Double G) := mapDomainAlgHom R R f d

abbrev left (d : R[G]) := embed d first
abbrev right (d : R[G]) := embed d second

def turns (R : Type*) (G : Type u) [CommRing R] [Group G] [Fintype G] : R[Double G] :=
  ∑ a : G, of R (Double G) (Double.flip a)

variable [Fintype G]

theorem embed_sum (f : G →* Double G) :
    embed d f = ∑ x : G, d.coeff x • of R (Double G) (f x) := by
  conv => lhs; rw [embed,← expansion d,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_of,mapDomainAlgHom_apply,mapDomain_single]

theorem embed_flag (hd : ∀ x, ¬ L x → d.coeff x = 0) (f : G →* Double G) (a : Prop) :
    embed d f ^ flag a = ∑ x : Letter L a, single (f x.val) (value d a x.val) := by
  by_cases ha : a
  · rw [flag,ite_eq_left ha,pow_one,embed_sum]
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro x hx
      rw [hd x (fun h => hx ⟨⟨x,by simp [allowed,ha,h]⟩,rfl⟩),zero_smul]
    intro x
    rw [value,ite_eq_left ha,smul_of]
  let _ : Unique (Letter L a) :=
    { default := ⟨1,by simp [allowed,ha]⟩
      uniq := fun x => Subtype.ext (show x.val = 1 from by simpa [allowed,ha] using x.property) }
  rw [Fintype.sum_unique,flag,ite_eq_right ha,pow_zero,value,ite_eq_right ha]
  change _ = single (f 1) (1 : R)
  rw [map_one,← of_apply,map_one]

theorem commute_sides : Commute (left d) (right d) := by
  rw [left,right,embed_sum,embed_sum]
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  apply Commute.smul_left
  apply Commute.smul_right
  change _ * _ = _ * _
  rw [← map_mul,← map_mul,first_second,second_first]

theorem first_turn (x : G) : Commute (of R (Double G) (first x)) (turns R G) := by
  rw [turns,Commute,SemiconjBy,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft x)
  intro a
  rw [← map_mul,← map_mul]
  apply congrArg
  change first x * Double.flip a = Double.flip (x*a) * first x
  apply Double.ext
  · exact (mul_one _).symm
  · change 1*a⁻¹ = (x*a)⁻¹*x
    simp [mul_assoc]
  · rfl

theorem second_turn (x : G) : Commute (of R (Double G) (second x)) (turns R G) := by
  rw [turns,Commute,SemiconjBy,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight x⁻¹)
  intro a
  rw [← map_mul,← map_mul]
  apply congrArg
  change second x * Double.flip a = Double.flip (a*x⁻¹) * second x
  apply Double.ext
  · change 1*a = a*x⁻¹*x
    simp
  · change x*a⁻¹ = (a*x⁻¹)⁻¹*1
    simp
  · rfl

theorem left_turn : Commute (left d) (turns R G) := by
  rw [left,embed_sum]
  exact Commute.sum_left _ _ _ fun a _ => (first_turn a).smul_left _

theorem right_turn : Commute (right d) (turns R G) := by
  rw [right,embed_sum]
  exact Commute.sum_left _ _ _ fun a _ => (second_turn a).smul_left _

theorem change_side (hc : Central d) : right d * turns R G = left d * turns R G := by
  rw [left_turn.eq,right,left,embed_sum,embed_sum,turns,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Fintype.sum_equiv (MulAut.conj a).toEquiv
  intro b
  have he : d.coeff b = d.coeff ((MulAut.conj a).toEquiv b) :=
    hc.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨a,rfl⟩))
  rw [smul_mul_assoc,mul_smul_comm,he,← map_mul,← map_mul]
  apply congrArg
  apply congrArg
  change second b * Double.flip a = Double.flip a * first (a*b*a⁻¹)
  apply Double.ext
  · change 1*a = a*1
    simp
  · change b*a⁻¹ = a⁻¹*(a*b*a⁻¹)
    simp [mul_assoc]
  · rfl

end AWC.Sheets
