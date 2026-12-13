module

public import AWC.LocalProduct
public import Mathlib.Tactic.Group

/-! # Four exchanges of sheets give the genus-one relation -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
open scoped Classical MonoidAlgebra
open MonoidAlgebra

def crossing (w a b c d : G) :=
  first w * Double.flip a * Double.flip b * Double.flip c * Double.flip d

theorem crossing_iff (w x b y d : G) :
    crossing w (x*b) b (y*b) d = 1 ↔ d = y*x*b ∧ w*x = y*x*y⁻¹ := by
  have hl : (crossing w (x*b) b (y*b) d).l = w*x*y*b*d⁻¹ := by
    change (((w*(x*b))*b⁻¹)*(y*b))*d⁻¹ = _
    group
  have hr : (crossing w (x*b) b (y*b) d).r = (y*x*b)⁻¹*d := by
    change ((1*(x*b)⁻¹*b)*(y*b)⁻¹)*d = _
    group
  have hs : (crossing w (x*b) b (y*b) d).s = plain := rfl
  rw [Double.eq_one,hl,hr,hs,eq_self_iff_true,and_true,inv_mul_eq_one,eq_comm (a:=y*x*b),
    mul_inv_eq_one,and_comm]
  apply and_congr_right
  rintro rfl
  rw [mul_left_inj,eq_mul_inv_iff_mul_eq]

theorem branch_eval (w : Word p n G) :
    wordEval (fun u : Branch p G => of ℤ (Double G) (first u.val)) w =
      of ℤ (Double G) (first (product w)) := by
  rw [wordEval,product,map_list_prod,map_list_prod,List.map_map,List.map_map]
  rfl

variable [Fintype G]

theorem four_coefficient (w : Word p n G) :
    ((of ℤ (Double G) (first (product w)) * flips G ^ 4).coeff 1) =
      ∑ _b : G, ∑ x : G, ∑ y : G, if relation (x,y,w) then (1 : ℤ) else 0 := by
  rw [show flips G ^ 4 = flips G * flips G * flips G * flips G by
    rw [show 4 = 3+1 from rfl,pow_succ,pow_succ,pow_two]]
  simp only [mul_assoc,flips,Finset.sum_mul]
  simp only [Finset.mul_sum,← mul_assoc,coeff_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro x
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro y
  simp only [← map_mul]
  simp only [of_apply,coeff_single,Finsupp.single_apply]
  change _ = ∑ d : G, if crossing (product w) (x*b) b (y*b) d = 1 then (1 : ℤ) else 0
  simp only [crossing_iff,ite_and,relation]
  rw [Fintype.sum_ite_eq']
  by_cases h : product w*x = y*x*y⁻¹ <;> simp [h]

theorem coefficient_count (p n : ℕ) (G : Type*) [Group G] [Fintype G] :
    (c₀ p G ^ n * flips G ^ 4).coeff 1 = (Nat.card G : ℤ) * allCount p n G := by
  rw [c₀,push,sum_words,Finset.sum_mul,coeff_sum,Finsupp.finsetSum_apply]
  simp only [branch_eval,four_coefficient]
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    allCount,sum_count]
  unfold Data
  rw [Fintype.sum_prod_type]
  apply congrArg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm,Fintype.sum_prod_type]

end AWC.Sheets
