-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.LocalLabels
public import Mathlib.Tactic.Group
public import AWC.Moment

/-! # The product of local weights at all branch points -/

@[expose] public section
noncomputable section
namespace AWC.Sheets

section
section
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open Side Double
universe u
variable {G : Type u} {R : Type*} [Group G] [CommRing R] {w : R[G]} {L : G → Prop} {r n : ℕ}

def weight (w : R[G]) (d : Profile) (x : Double G) : R :=
  match d with
  | .split a b => value w a x.l * value w b x.r
  | .ramified m => value w m (x.l * x.r)

variable [Fintype G]

def pointSum (w : R[G]) (L : G → Prop) (d : Profile) : R[Double G] :=
  ∑ x : Label L d, single x.val (weight w d x.val)

def factors (w : R[G]) (a b k : ℕ) : R[Double G] :=
  left w ^ a * right w ^ b * turns R G ^ k

theorem point_eq (hw : ∀ x, ¬ L x → w.coeff x = 0) (d : Profile) :
    pointSum w L d = factors w d.left d.right d.turns := by
  rw [pointSum,factors,left,right]
  cases d with
  | split a b =>
    rw [← (splitLabel L a b).sum_comp,Fintype.sum_prod_type]
    change _ = embed w first ^ flag a * embed w second ^ flag b * turns R G ^ flag (plain = cross)
    rw [embed_flag hw,embed_flag hw,flag,ite_eq_right (by decide),pow_zero,mul_one,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [single_mul_single,first_second]
    rfl
  | ramified m =>
    rw [← (turnLabel L m).sum_comp,Fintype.sum_prod_type]
    change _ = embed w first ^ flag m * embed w second ^ 0 * turns R G ^ flag (cross = cross)
    rw [embed_flag hw,pow_zero,mul_one,flag,ite_eq_left rfl,pow_one,turns,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [of_apply,single_mul_single,mul_one]
    change single (⟨x.val*y,y⁻¹,cross⟩ : Double G) (value w m (x.val*y*y⁻¹)) = _
    rw [mul_inv_cancel_right]
    exact congrArg (fun a => single a _) (Double.ext rfl (one_mul _).symm rfl)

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

theorem point_product (hw : ∀ x, ¬ L x → w.coeff x = 0) (d : Fin r → Profile) :
    (List.ofFn (fun i => pointSum w L (d i))).prod =
      factors w (∑ i, (d i).left) (∑ i, (d i).right) (∑ i, (d i).turns) := by
  induction r with
  | zero => simp [factors]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,point_eq hw,ih (fun i => d i.succ),factors_mul,
      Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => (d i).right),
      Fin.sum_univ_succ (fun i => (d i).turns)]

theorem four_turns (hc : Central w) (hw : ∀ x, ¬ L x → w.coeff x = 0) (d : Fin r → Profile) (h : ∑ i, (d i).turns = 4)
    (hn : ∑ i, (d i).marks = n) :
    (List.ofFn (fun i => pointSum w L (d i))).prod = left w ^ n * turns R G ^ 4 := by
  simp only [Profile.marks,Finset.sum_add_distrib] at hn
  rw [point_product hw,h,transfer_powers hc _ _ 3,hn]

end

/-! ## Four exchanges of sheets give the genus-one relation -/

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

variable {R : Type*} [CommRing R] [Fintype G]

theorem cross_coefficient (w : G) :
    ((of R (Double G) (first w) * turns R G ^ 4).coeff 1) =
      ∑ _b : G, ∑ x : G, ∑ y : G, if w*x = y*x*y⁻¹ then (1 : R) else 0 := by
  rw [show turns R G ^ 4 = turns R G * turns R G * turns R G * turns R G by
    rw [show 4 = 3+1 from rfl,pow_succ,pow_succ,pow_two]]
  simp only [mul_assoc,turns,Finset.sum_mul]
  simp only [Finset.mul_sum,← mul_assoc,coeff_sum,_root_.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro x
  apply Fintype.sum_equiv (Equiv.mulRight b)
  intro y
  simp only [← map_mul]
  simp only [of_apply,coeff_single, Finsupp.single_apply, @eq_comm (Double G) 1]
  change _ = ∑ d : G, if crossing w (x*b) b (y*b) d = 1 then (1 : R) else 0
  simp only [crossing_iff,ite_and]
  rw [Fintype.sum_ite_eq']

theorem reduces_to_moment (w : R[G]) :
    (left w ^ n * turns R G ^ 4).coeff 1 = (Nat.card G : R) * moment n w := by
  rw [left,embed,← map_pow]
  change (embed (w^n) first * _).coeff _ = _
  rw [embed_sum,Finset.sum_mul,coeff_sum,_root_.sum_apply]
  simp only [smul_mul_assoc,coeff_smul,_root_.smul_apply,smul_eq_mul,
    cross_coefficient,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    moment_sum]
  apply congrArg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← eq_mul_inv_iff_mul_eq,mul_ite,mul_one,mul_zero]
  rw [Fintype.sum_ite_eq']

end

/-! ## The assignment count for any four branch points and any number of marked lifts -/

open MonoidAlgebra
open scoped MonoidAlgebra Classical
variable {R G : Type*} [CommRing R] [Group G] {L : G → Prop} {r : ℕ}

abbrev ArrayOf (L : G → Prop) (d : Fin r → Profile) :=
  {x : ∀ i, Label L (d i) // (List.ofFn (fun i => (x i).val)).prod = 1}

def score (w : R[G]) {d : Fin r → Profile} (x : ArrayOf L d) :=
  ∏ i, weight w (d i) (x.val i).val

theorem point_tally [Fintype G] (w : R[G]) (d : Fin r → Profile) :
    ((List.ofFn (fun i => pointSum w L (d i))).prod).coeff 1 =
      tally (fun x : ArrayOf L d => score w x) := by
  simp only [pointSum]
  rw [finite_word_expansion,coeff_sum,_root_.sum_apply]
  unfold score ArrayOf
  rw [tally_subtype (f:=fun x : ∀ i, Label L (d i) => ∏ i, weight w (d i) (x i).val),
    tally_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_single (fun i => (x i).val) (fun i => weight w (d i) (x i).val),
    coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end AWC.Sheets
