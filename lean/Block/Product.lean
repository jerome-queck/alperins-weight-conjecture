module

public import Block.Sides

/-! # The product of local weights at all branch points -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G R : Type u} [Group G] [CommRing R] {w : R[G]} {p r n : ℕ}

def weight (w : R[G]) (d : Profile) (x : Double G) : R :=
  match d with
  | .split a b => value w a x.l * value w b x.r
  | .ramified m => value w m (x.l * x.r)

variable [Fintype G]

def point (w : R[G]) (p : ℕ) (d : Profile) : R[Double G] :=
  ∑ x : Label p d G, single x.val (weight w d x.val)

def factors (w : R[G]) (a b k : ℕ) : R[Double G] :=
  left w ^ a * right w ^ b * turns R G ^ k

theorem point_eq (hw : Supported p w) (d : Profile) :
    point w p d = factors w d.left d.right d.turns := by
  rw [point,factors,left,right]
  cases d with
  | split a b =>
    rw [← (splitLabel p a b).sum_comp,Fintype.sum_prod_type]
    change _ = embed w first ^ flag a * embed w second ^ flag b * turns R G ^ flag (plain = cross)
    rw [embed_flag hw,embed_flag hw,flag,ite_eq_right (by decide),pow_zero,mul_one,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [single_mul_single,first_second]
    rfl
  | ramified m =>
    rw [← (turnLabel p m).sum_comp,Fintype.sum_prod_type]
    change _ = embed w first ^ flag m * embed w second ^ 0 * turns R G ^ flag (cross = cross)
    rw [embed_flag hw,pow_zero,mul_one,flag,ite_eq_left rfl,pow_one,turns,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [of_apply,single_mul_single,mul_one]
    change single (⟨x.val*y,y⁻¹,cross⟩ : Double G) (value w m (x.val*y*y⁻¹)) = _
    rw [mul_inv_cancel_right]
    exact congrArg (fun a => single a _) (same rfl (one_mul _).symm rfl)

theorem factors_mul (a b c d e f : ℕ) :
    factors w a b c * factors w d e f = factors w (a+d) (b+e) (c+f) := by
  have hc : Commute (turns R G ^ c) (left w ^ d * right w ^ e) :=
    (left_turn.symm.pow_pow _ _).mul_right (right_turn.symm.pow_pow _ _)
  rw [factors,factors,factors,pow_add,pow_add,pow_add,hc.mul_mul_mul_comm,
    ((commute_sides (d:=w)).symm.pow_pow b d).mul_mul_mul_comm]

theorem transfer_powers (hc : Central w) (a b k : ℕ) :
    factors w a b (k+1) = left w ^ (a+b) * turns R G ^ (k+1) := by
  induction b generalizing a with
  | zero => simp [factors]
  | succ b ih =>
    rw [← Nat.add_assoc,add_right_comm]
    rw [← ih,factors,factors,pow_succ (right w),pow_succ (left w),pow_succ' (turns R G),
      ← mul_assoc,← mul_assoc,← mul_assoc]
    rw [mul_assoc _ (right w),change_side hc,← mul_assoc,
      ((commute_sides (d:=w)).symm.pow_left b).right_comm]

theorem point_product (hw : Supported p w) (d : Fin r → Profile) :
    (List.ofFn (fun i => point w p (d i))).prod =
      factors w (∑ i, (d i).left) (∑ i, (d i).right) (∑ i, (d i).turns) := by
  induction r with
  | zero => simp [factors]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,point_eq hw,ih (fun i => d i.succ),factors_mul,
      Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (d i).right),
      Fin.sum_univ_succ (fun i => (d i).turns)]

theorem four_turns (hc : Central w) (hw : Supported p w) (d : Fin r → Profile) (h : ∑ i, (d i).turns = 4)
    (hn : ∑ i, (d i).marks = n) :
    (List.ofFn (fun i => point w p (d i))).prod = left w ^ n * turns R G ^ 4 := by
  simp only [Profile.marks,Finset.sum_add_distrib] at hn
  rw [point_product hw,h,transfer_powers hc _ _ 3,hn]

end AWC.Block.Marked
