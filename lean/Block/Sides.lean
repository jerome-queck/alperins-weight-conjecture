module

public import Block.Labels

/-! # Class functions and exchange of the two sheets -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [CommRing R] {d : R[G]} {p : ℕ}

def value (d : R[G]) (m : Prop) (x : G) : R := if m then d.coeff x else 1

theorem value_conj (hc : Central d) (m : Prop) (x a : G) :
    value d m (x*a*x⁻¹) = value d m a := by
  rw [value,value,← hc.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr
    (isConj_iff.mpr ⟨x,rfl⟩) : ConjClasses.mk a = ConjClasses.mk (x*a*x⁻¹))]

abbrev embed (d : R[G]) (f : G →* Double G) := mapDomainAlgHom R R f d

abbrev left (d : R[G]) := embed d first
abbrev right (d : R[G]) := embed d second

def turns (R G : Type u) [CommRing R] [Group G] [Fintype G] : R[Double G] :=
  ∑ a : G, of R (Double G) (Double.flip a)

variable [Fintype G]

theorem embed_sum (f : G →* Double G) :
    embed d f = ∑ x : G, d.coeff x • of R (Double G) (f x) := by
  conv => lhs; rw [embed,← expansion d,map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_of,mapDomainAlgHom_apply,mapDomain_single]

theorem embed_flag (hd : Supported p d) (f : G →* Double G) (a : Prop) :
    embed d f ^ flag a = ∑ x : Letter p a G, single (f x.val) (value d a x.val) := by
  by_cases ha : a
  · rw [flag,ite_eq_left ha,pow_one,embed_sum]
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro x hx
      rw [hd x (fun h => hx ⟨⟨x,by simp [accept,ha,h]⟩,rfl⟩),zero_smul]
    intro x
    rw [value,ite_eq_left ha,smul_of]
  let _ : Unique (Letter p a G) :=
    { default := ⟨1,by simp [accept,ha]⟩
      uniq := fun x => Subtype.ext (show x.val = 1 from by simpa [accept,ha] using x.property) }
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
  apply same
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
  apply same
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
  apply same
  · change 1*a = a*1
    simp
  · change b*a⁻¹ = a⁻¹*(a*b*a⁻¹)
    simp [mul_assoc]
  · rfl

end AWC.Block.Marked
