module

public import AWC.FlipCoefficient

/-! # The assignment count for any four branch points and any number of marked lifts -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
open scoped Classical MonoidAlgebra
open MonoidAlgebra

theorem finite_word_expansion {A : Type*} [Semiring A] (I : Fin r → Type*) [∀ i, Fintype (I i)]
    (f : ∀ i, I i → A) :
    (List.ofFn (fun i => ∑ x, f i x)).prod =
      ∑ x : ∀ i, I i, (List.ofFn fun i => f i (x i)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => I i.succ) (fun i => f i.succ),
      Finset.sum_mul,← (Fin.consEquiv I).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply]
    simp only [Fin.cons_zero,Fin.cons_succ]

abbrev Assignment (p : ℕ) (d : Fin r → Profile) (G : Type*) [Group G] :=
  {x : ∀ i, Local p (d i) G // (List.ofFn (fun i => (x i).val)).prod = 1}

def values {d : Fin r → Profile} (x : Assignment p d G) (i : Fin r) : Double G :=
  (x.val i).val

theorem values_inj {d : Fin r → Profile} : Injective (values (p:=p) (G:=G) (d:=d)) :=
  fun _ _ e => Subtype.ext (funext fun i => Subtype.ext (congrFun e i))

theorem count_of_product [Fintype G] (p : ℕ) (d : Fin r → Profile) :
    ((List.ofFn (fun i => atPoint p G (d i))).prod).coeff 1 =
      (Nat.card (Assignment p d G) : ℤ) := by
  simp only [atPoint]
  rw [finite_word_expansion,coeff_sum,Finsupp.finsetSum_apply,Assignment,sum_count]
  apply Finset.sum_congr rfl
  intro x _
  have he : (List.ofFn fun i => of ℤ (Double G) (x i).val).prod =
      of ℤ (Double G) (List.ofFn fun i => (x i).val).prod := by
    rw [map_list_prod,List.map_ofFn]
    rfl
  rw [he,of_apply,coeff_single,Finsupp.single_apply]

theorem assignment_count [Finite G] (p : ℕ) (d : Fin r → Profile)
    (h : ∑ i, (d i).turns = 4) (hn : ∑ i, (d i).marks = n) :
    Nat.card (Assignment p d G) = Nat.card G * allCount p n G := by
  let _ := Fintype.ofFinite G
  have he := count_of_product (G:=G) p d
  rw [four_turns d h hn,coefficient_count] at he
  exact_mod_cast he.symm

end AWC.Sheets
