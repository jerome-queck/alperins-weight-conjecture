module

public import AWC.Transition
public import AWC.ClassSum

/-!
# From traces to ordered tuples

The relation (u₁⋯uₙ)x = yxy⁻¹ is equivalent to [x,y]u₁⋯uₙ = 1.
Tuples here are actual ordered tuples, with no conjugation quotient.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra Classical
open MonoidAlgebra

abbrev Word (p n : ℕ) (G : Type*) [Group G] := List.Vector (Branch p G) n
abbrev Data (p n : ℕ) (G : Type*) [Group G] := G × G × Word p n G

variable {p n : ℕ} {G : Type*} [Group G]

def product (w : Word p n G) : G := (w.val.map Subtype.val).prod

def relation (d : Data p n G) : Prop := product d.2.2 * d.1 = d.2.1 * d.1 * d.2.1⁻¹

def generated (d : Data p n G) : Subgroup G :=
  Subgroup.closure (insert d.1 (insert d.2.1 {u | u ∈ d.2.2.val.map Subtype.val}))

def allCount (p n : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {d : Data p n G // relation d}

def generatingCount (p n : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card {d : Data p n G // relation d ∧ generated d = ⊤}

theorem sum_count {X : Type*} [Fintype X] (P : X → Prop) :
    (Nat.card {x : X // P x} : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

theorem word_sign (w : Word p n G) :
    wordEval (fun u : Branch p G => -(of ℤ G u.val)) w =
      (-1 : ℤ)^n • of ℤ G (product w) := by
  have e (l : List (Branch p G)) :
      (l.map (fun u => -(of ℤ G u.val))).prod =
        (-1 : ℤ)^l.length • of ℤ G (l.map Subtype.val).prod := by
    induction l with
    | nil => simp [one_def]
    | cons u l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ, List.map_cons,
        List.prod_cons, map_mul, mul_smul_comm, neg_mul, mul_smul, neg_one_smul]
  exact (e w.val).trans (by rw [w.property]; rfl)

variable [Finite G]

theorem branch_power [Fintype (Branch p G)] (x : G) :
    (1 - pSum p ℤ G)^n * of ℤ G x =
      ∑ w : Word p n G, (-1 : ℤ)^n • of ℤ G (product w * x) := by
  rw [branch_sum, sum_words, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [word_sign, smul_mul_assoc, ← map_mul]

theorem at_class [Fintype G] [Fintype (Branch p G)] (x : G) :
    (centSize x : ℤ) * (U p ℤ G ^ n) (basisVec ℤ (ConjClasses.mk x)) (ConjClasses.mk x) =
      (-1 : ℤ)^n * ∑ y : G, ∑ w : Word p n G, if relation (x,y,w) then (1 : ℤ) else 0 := by
  rw [← classes_of, U_pow, ← transfer_coeff, coeff_transfer_sum, branch_power, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul_apply, of_apply, coeff_single, Finsupp.single_apply]
  rfl

theorem tuple_trace [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] (p n : ℕ) :
    (Nat.card G : ℤ) * (transition p G ^ n).trace = (-1 : ℤ)^n * allCount p n G := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Branch p G)
  rw [transition, ← map_pow, Matrix.trace, weighted_classes, allCount, sum_count,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  change (centSize x : ℤ) * LinearMap.toMatrixAlgEquiv' _ (ConjClasses.mk x) _ = _
  rw [mat_apply, at_class]

universe u

theorem all_congruence (p s : ℕ) [Fact p.Prime] (k G : Type u)
    [Field k] [CharP k p] [IsAlgClosed k] [Group G] [Finite G] :
    (p : ℤ)^(s+1) ∣ (-1 : ℤ)^(p^(s+2)) * allCount p (p^(s+2)) G -
      (Nat.card G : ℤ) * ((Nat.card (ConjClasses G) : ℤ) - z k G) := by
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [← tuple_trace, ← mul_sub]
  exact dvd_mul_of_dvd_right (transition_trace p s k G) _

end AWC
