module

public import Block.Crossing

/-! # Weighted sums of assignments satisfying the product relation -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {R : Type u} [CommRing R] {X Y : Type*} [Finite X] [Finite Y]

def tally (f : X → R) : R :=
  letI := Fintype.ofFinite X
  ∑ x, f x

theorem tally_sum [Fintype X] (f : X → R) : tally f = ∑ x, f x := by
  unfold tally
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem tally_equiv (e : X ≃ Y) (f : X → R) (g : Y → R) (h : ∀ x, f x = g (e x)) :
    tally f = tally g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [tally_sum,tally_sum]
  exact Fintype.sum_equiv e _ _ h

theorem tally_subtype (P : X → Prop) (f : X → R) :
    tally (fun x : Subtype P => f x.val) = tally (fun x => if P x then f x else 0) := by
  let _ := Fintype.ofFinite X
  rw [tally_sum,tally_sum]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · exact fun x h => ite_eq_right fun hx => h ⟨⟨x,hx⟩,rfl⟩
  exact fun x => (ite_eq_left x.property).symm

theorem tally_prod (f : Y → R) :
    tally (fun x : X × Y => f x.2) = Nat.card X * tally f := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [tally_sum,tally_sum,Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.card_eq_fintype_card]

variable {p r : ℕ} {G : Type u} [Group G]

theorem prod_single (g : Fin r → G) (f : Fin r → R) :
    (List.ofFn (fun i => single (g i) (f i))).prod =
      single (List.ofFn g).prod (∏ i, f i) := by
  induction r with
  | zero => simp [one_def]
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,List.ofFn_succ,List.prod_cons,
      Fin.prod_univ_succ f,ih (fun i => g i.succ) (fun i => f i.succ),single_mul_single]

abbrev ArrayOf (p : ℕ) (d : Fin r → Profile) (G : Type*) [Group G] :=
  {x : ∀ i, Label p (d i) G // (List.ofFn (fun i => (x i).val)).prod = 1}

def score (w : R[G]) {d : Fin r → Profile} (x : ArrayOf p d G) :=
  ∏ i, weight w (d i) (x.val i).val

theorem point_tally [Fintype G] (w : R[G]) (d : Fin r → Profile) :
    ((List.ofFn (fun i => point w p (d i))).prod).coeff 1 =
      tally (fun x : ArrayOf p d G => score w x) := by
  simp only [point]
  rw [finite_word_expansion,coeff_sum,Finsupp.finsetSum_apply]
  unfold score ArrayOf
  rw [tally_subtype (f:=fun x : ∀ i, Label p (d i) G => ∏ i, weight w (d i) (x i).val),
    tally_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_single (fun i => (x i).val) (fun i => weight w (d i) (x i).val),
    coeff_single,Finsupp.single_apply]

end AWC.Block.Marked
