-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.ExtendValuation
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # An ambient valued field for finding intersections of balls -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

section
abbrev U := (hyperfilter ℕ : Filter ℕ)
abbrev Hyper (α : Type*) := Germ U α

namespace Hyper

theorem repr {α : Type*} (a : Hyper α) : ∃ b : ℕ → α, (b : Hyper α) = a :=
  Germ.inductionOn a fun f => ⟨f,rfl⟩

scoped instance valueGroup : LinearOrderedCommGroupWithZero (Hyper Γ) where
  __ := Germ.instGroupWithZero
  __ := Germ.instCommMonoid
  __ := Germ.instLinearOrder
  __ := Germ.instOrderBot
  isBot_zero x := Germ.inductionOn x fun _ => Germ.coe_le.mpr (Eventually.of_forall fun _ => zero_le)
  mul_lt_mul_of_pos_left a := Germ.inductionOn a fun _f hf y z => Germ.inductionOn₂ y z
    fun _g _h hgh => Germ.coe_lt.mpr ((Germ.coe_lt.mp hf).mp
      ((Germ.coe_lt.mp hgh).mono fun _ => mul_lt_mul_of_pos_left))

def val (v : Valuation K Γ) : Valuation (Hyper K) (Hyper Γ) where
  toFun := Germ.map v
  map_zero' := congrArg (Germ.const (l := U)) (map_zero v)
  map_one' := congrArg (Germ.const (l := U)) (map_one v)
  map_mul' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul v (f i) (g i))
  map_add_le_max' x y := Germ.inductionOn₂ x y fun f g => by
    change Germ.map v (↑f + ↑g : Hyper K) ≤ max (Germ.map v (↑f : Hyper K)) (Germ.map v ↑g)
    rw [Germ.max_def]
    exact Germ.coe_le.mpr (Eventually.of_forall fun i => v.map_add (f i) (g i))

theorem val_const (v : Valuation K Γ) (x : K) :
    val v (Germ.const x) = Germ.const (v x) := rfl

theorem val_le (v : Valuation K Γ) (f g : ℕ → K) (r : ℕ → Γ) :
    val v ((f:Hyper K)-g) ≤ (r : Hyper Γ) ↔ ∀ᶠ n in U, v (f n - g n) ≤ r n :=
  Germ.coe_le

end Hyper

/-! ## Algebraic closedness of the ambient ultrapower -/

namespace Hyper
open Polynomial

theorem root_coefficients [IsAlgClosed K] (a : ℕ → K) {d : ℕ} (hd : 0 < d) (ha : a d = 1) :
    ∃ x : K, ∑ i ∈ Finset.range (d+1), a i * x^i = 0 := by
  let q := ∑ i ∈ Finset.range (d+1), C (a i) * X^i
  have hq : q.coeff d ≠ 0 := by
    simp [q,ha]
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root q (natDegree_pos_iff_degree_pos.mp
    (hd.trans_le (le_natDegree_of_ne_zero hq))).ne'
  exact ⟨x,by simpa [IsRoot,q,eval_finsetSum] using hx⟩

scoped instance algClosed [IsAlgClosed K] : IsAlgClosed (Hyper K) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  choose a ha using fun i => repr (p.coeff i)
  let d := p.natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have he : ∀ᶠ n in U, a d n = 1 := Germ.coe_eq.mp ((ha d).trans hm.coeff_natDegree)
  have hx : ∀ n, ∃ x : K, a d n = 1 → ∑ i ∈ Finset.range (d+1), a i n * x^i = 0 := by
    intro n
    by_cases h : a d n = 1
    · obtain ⟨x,hx⟩ := root_coefficients (fun i => a i n) hd h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose x hx using hx
  let g := Germ.coeRingHom (R := K) U
  have hz : g (∑ i ∈ Finset.range (d+1), a i * x^i) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [he] with n hn
    simpa only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply] using hx n hn
  rw [map_sum] at hz
  simp only [map_mul,map_pow,show ∀ i, g (a i) = p.coeff i from ha] at hz
  exact ⟨g x,by rw [eval_eq_sum_range]; exact hz⟩

end Hyper

end

/-! ## Countable families of nested balls have a point in the ultrapower -/

namespace Hyper

theorem diagonal (p : ℕ → ℕ → K → Prop)
    (h : ∀ k, ∀ᶠ n in U, ∃ x, ∀ i < k, p i n x) :
    ∃ x : ℕ → K, ∀ i, ∀ᶠ n in U, p i n (x n) := by
  classical
  let q := fun n k => ∃ x, ∀ i < k, p i n x
  let d := fun n => Nat.findGreatest (q n) n
  have hd (n : ℕ) : q n (d n) :=
    Nat.findGreatest_spec (Nat.zero_le n) ⟨0,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  choose x hx using hd
  refine ⟨x,fun i => ?_⟩
  have hu : U ≤ (atTop : Filter ℕ) := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  filter_upwards [(eventually_ge_atTop (i+1)).filter_mono hu,h (i+1)] with n hn hq
  exact hx n i (Nat.le_findGreatest (P := q n) hn hq)

theorem intersect_sequence (v : Valuation K Γ) (a : ℕ → Hyper K) (r : ℕ → Hyper Γ)
    (h : ∀ i j, val v (a i - a j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, val v (x - a i) ≤ r i := by
  choose b hb using fun i => repr (a i)
  choose t ht using fun i => repr (r i)
  have ha (i j : ℕ) : ∀ᶠ n in U, v (b i n - b j n) ≤ max (t i n) (t j n) := by
    have he := h i j
    rw [← hb i,← hb j,← ht i,← ht j,Germ.max_def] at he
    exact (val_le v (b i) (b j) (fun n => max (t i n) (t j n))).mp he
  have hd (k : ℕ) : ∀ᶠ n in U, ∃ x, ∀ i < k, v (x - b i n) ≤ t i n := by
    have he : ∀ᶠ n in U, ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
        v (b i n - b j n) ≤ max (t i n) (t j n) := by
      apply (eventually_all_finset _).mpr
      exact fun i _ => (eventually_all_finset _).mpr (fun j _ => ha i j)
    filter_upwards [he] with n hn
    rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨0,by simp⟩
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (Finset.range k) (fun i => t i n)
      ⟨0,Finset.mem_range.mpr hk⟩
    exact ⟨b i n,fun j hj => (hn i hi j (Finset.mem_range.mpr hj)).trans_eq
      (max_eq_right (hm j (Finset.mem_range.mpr hj)))⟩
  obtain ⟨x,hx⟩ := diagonal (fun i n x => v (x-b i n) ≤ t i n) hd
  exact ⟨x,fun i => by rw [← hb i,← ht i];exact (val_le v x (b i) (t i)).mpr (hx i)⟩

theorem intersect {I : Type*} [Countable I] (v : Valuation K Γ)
    (a : I → Hyper K) (r : I → Hyper Γ)
    (h : ∀ i j, val v (a i - a j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, val v (x - a i) ≤ r i := by
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨0,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨f,hf⟩ := exists_surjective_nat I
    obtain ⟨x,hx⟩ := intersect_sequence v (a ∘ f) (r ∘ f) (fun i j => h _ _)
    exact ⟨x,fun i => by obtain ⟨j,rfl⟩ := hf i;exact hx j⟩

end Hyper

/-! ## Relative valuation error and immediate extensions -/

variable {v : Valuation K Γ} {x y a b : K}

def Approx (v : Valuation K Γ) (x a : K) : Prop := v (a-x) < v x

namespace Approx

theorem refl (hx : x ≠ 0) : Approx v x x := by
  rw [Approx,sub_self,map_zero]; exact pos_of_ne_zero (v.ne_zero_iff.mpr hx)

theorem value (h : Approx v x a) : v a = v x := v.map_eq_of_sub_lt h

theorem pos (h : Approx v x a) : 0 < v x := zero_le.trans_lt h

theorem left (h : Approx v x a) : x ≠ 0 := v.ne_zero_iff.mp h.pos.ne'

theorem right (h : Approx v x a) : a ≠ 0 := v.ne_zero_iff.mp (h.value.trans_ne h.pos.ne')

theorem trans (ha : Approx v x a) (hb : Approx v a b) : Approx v x b := by
  have he := (v.map_add (b-a) (a-x)).trans_lt (max_lt (hb.trans_eq ha.value) ha)
  simpa only [Approx,sub_add_sub_cancel] using he

theorem mul (ha : Approx v x a) (hb : Approx v y b) : Approx v (x*y) (a*b) := by
  rw [Approx,show a*b-x*y = (a-x)*b+x*(b-y) from by ring,map_mul]
  apply (v.map_add _ _).trans_lt
  rw [map_mul,map_mul,hb.value]
  exact max_lt (mul_lt_mul_of_pos_right ha hb.pos) (mul_lt_mul_of_pos_left hb ha.pos)

theorem inv (ha : Approx v x a) : Approx v x⁻¹ a⁻¹ := by
  rw [Approx,inv_sub_inv ha.right ha.left,map_div₀,map_mul,v.map_sub_swap,
    map_inv₀,ha.value,div_lt_iff₀ (mul_pos ha.pos ha.pos),← mul_assoc,
    inv_mul_cancel₀ ha.pos.ne',one_mul]
  exact ha

theorem div (ha : Approx v x a) (hb : Approx v y b) : Approx v (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ha.mul hb.inv

theorem prod {I : Type*} (s : Multiset I) {f g : I → K}
    (h : ∀ i ∈ s, Approx v (f i) (g i)) :
    Approx v (s.map f).prod (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (refl (v := v) (one_ne_zero : (1:K) ≠ 0))
  | @cons i s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end Approx

end AWC.Valued
