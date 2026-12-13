module

public import AWC.FlipClass

/-! # Combining the local constraints of a double cover -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
open scoped Classical MonoidAlgebra
open MonoidAlgebra

variable [Fintype G]

def atPoint (p : ℕ) (G : Type*) [Group G] [Fintype G] (d : Profile) : ℤ[Double G] :=
  ∑ x : Local p d G, of ℤ (Double G) x.val

def term (p : ℕ) (G : Type*) [Group G] [Fintype G] (a b k : ℕ) : ℤ[Double G] :=
  c₀ p G ^ a * c₁ p G ^ b * flips G ^ k

theorem atPoint_eq (d : Profile) :
    atPoint p G d = term p G d.left d.right d.turns := by
  rw [atPoint,term,c₀,c₁]
  cases d with
  | split a b =>
    rw [← (splitEquiv p a b).sum_comp,Fintype.sum_prod_type]
    change _ = push p first ^ flag a * push p second ^ flag b * flips G ^ flag (plain = cross)
    rw [push_flag,push_flag,flag,ite_eq_right (by decide),pow_zero,mul_one,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← map_mul,first_second]
    rfl
  | ramified m =>
    rw [← (turnEquiv p m).sum_comp,Fintype.sum_prod_type]
    change _ = push p first ^ flag m * push p second ^ 0 * flips G ^ flag (cross = cross)
    rw [push_flag,pow_zero,mul_one,flag,ite_eq_left rfl,pow_one,flips,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← map_mul]
    exact congrArg _ (same rfl (one_mul _).symm rfl)

theorem term_mul (a b c d e f : ℕ) :
    term p G a b c * term p G d e f = term p G (a+d) (b+e) (c+f) := by
  have hc : Commute (flips G ^ c) (c₀ p G ^ d * c₁ p G ^ e) :=
    (commute_left.symm.pow_pow _ _).mul_right (commute_right.symm.pow_pow _ _)
  rw [term,term,term,pow_add,pow_add,pow_add,hc.mul_mul_mul_comm,
    ((commute_sheets (p:=p) (G:=G)).symm.pow_pow b d).mul_mul_mul_comm]

theorem transfer_powers (a b k : ℕ) :
    term p G a b (k+1) = c₀ p G ^ (a+b) * flips G ^ (k+1) := by
  induction b generalizing a with
  | zero => simp [term]
  | succ b ih =>
    rw [← Nat.add_assoc,add_right_comm]
    rw [← ih,term,term,pow_succ (c₁ p G),pow_succ (c₀ p G),pow_succ' (flips G),
      ← mul_assoc,← mul_assoc,← mul_assoc]
    rw [mul_assoc _ (c₁ p G),switch_step,← mul_assoc,
      ((commute_sheets (p:=p) (G:=G)).symm.pow_left b).right_comm]

theorem product_atPoint (d : Fin r → Profile) :
    (List.ofFn (fun i => atPoint p G (d i))).prod =
      term p G (∑ i, (d i).left) (∑ i, (d i).right) (∑ i, (d i).turns) := by
  induction r with
  | zero => simp [term]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,atPoint_eq,ih (fun i => d i.succ),term_mul,
      Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (d i).right),
      Fin.sum_univ_succ (fun i => (d i).turns)]

theorem four_turns (d : Fin r → Profile) (h : ∑ i, (d i).turns = 4)
    (hn : ∑ i, (d i).marks = n) :
    (List.ofFn (fun i => atPoint p G (d i))).prod = c₀ p G ^ n * flips G ^ 4 := by
  simp only [Profile.marks,Finset.sum_add_distrib] at hn
  rw [product_atPoint,h,transfer_powers _ _ 3,hn]

end AWC.Sheets
