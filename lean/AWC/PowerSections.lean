-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Section spaces with coefficients raised to a Frobenius power -/

@[expose] public section
noncomputable section
namespace AWC.Curve

section
open Module Submodule Function
variable {S k L I T : Type*} [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L]

section
structure Power (S k L : Type*) [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L] where
  σ : S ≃+* k
  q : L →+* L
  compat : ∀ (a : S) (x : L), q (a • x) = σ a • q x

namespace Power
variable (P : Power S k L) [Fintype T]

def eval (b x : T → L) : L := ∑ t, P.q (x t) * b t

theorem eval_add (b x y : T → L) :
    P.eval b (x+y) = P.eval b x + P.eval b y := by
  simp only [eval, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem eval_smul (b x : T → L) (c : S) :
    P.eval b (c • x) = P.σ c • P.eval b x := by
  simp only [eval, Pi.smul_apply, P.compat, smul_mul_assoc, Finset.smul_sum]

theorem eval_inj {b : T → L} (hb : LinearIndependent P.q.fieldRange b) :
    Injective (P.eval b) := by
  intro x y he
  have h : ∑ t, P.q.rangeRestrictField (x t-y t) • b t = 0 := by
    change ∑ t, P.q (x t-y t) * b t = 0
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  funext t
  exact sub_eq_zero.mp ((map_eq_zero_iff _ P.q.rangeRestrictField.injective).mp
    (Fintype.linearIndependent_iff.mp hb _ h t))

def space (b : T → L) (D : T → Submodule S L) : Submodule k L where
  carrier := {z | ∃ x : T → L, (∀ t, x t ∈ D t) ∧ P.eval b x = z}
  zero_mem' := ⟨0,fun t => (D t).zero_mem,by simp [eval]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun t => (D t).add_mem (hx _) (hy _),P.eval_add b x y⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := P.σ.surjective c
    exact ⟨a • x,fun t => (D t).smul_mem _ (hx _),P.eval_smul b x a⟩

variable {P} {b : T → L} {D : T → Submodule S L}

theorem term (P : Power S k L) (b : T → L) (D : T → Submodule S L)
    (t : T) {x : L} (hx : x ∈ D t) : P.q x * b t ∈ P.space b D := by
  classical
  refine ⟨Pi.single t x, fun j => ?_,?_⟩
  · by_cases he : j = t
    · subst j; simpa
    rw [Pi.single_eq_of_ne he]
    exact (D j).zero_mem
  · rw [eval,Finset.sum_eq_single t]
    · rw [Pi.single_eq_same]
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy,map_zero,zero_mul]
    · simp

theorem space_le {Z : Submodule k L} (h : ∀ t, ∀ x ∈ D t, P.q x * b t ∈ Z) :
    P.space b D ≤ Z := by
  rintro _ ⟨x,hx,rfl⟩
  exact Z.sum_mem fun t _ => h t _ (hx _)

theorem space_dim (hb : LinearIndependent P.q.fieldRange b)
    (D : T → Submodule S L) [∀ t, FiniteDimensional S (D t)] :
    finrank k (P.space b D) = ∑ t, finrank S (D t) := by
  let F : (∀ t, D t) →+ P.space b D :=
    { toFun x := ⟨P.eval b (fun t => (x t).val), _, fun t => (x t).property, rfl⟩
      map_zero' := Subtype.ext (by simp [eval])
      map_add' x y := Subtype.ext (P.eval_add b (fun t => (x t).val) (fun t => (y t).val)) }
  have hf : Bijective F := by
    constructor
    · intro x y h
      have he : P.eval b (fun t => (x t).val) = P.eval b (fun t => (y t).val) :=
        congrArg Subtype.val h
      exact funext fun t => Subtype.ext (congrFun (P.eval_inj hb he) t)
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨fun t => ⟨_,hx t⟩,rfl⟩
  have he := lift_rank_eq_of_equiv_equiv P.σ (AddEquiv.ofBijective F hf)
    P.σ.bijective (fun c x => Subtype.ext (P.eval_smul b (fun t => (x t).val) c))
  rw [← finrank_pi_fintype S]
  simpa only [finrank, Cardinal.toNat_lift] using (congrArg Cardinal.toNat he).symm

end Power

end

/-! ## Changing columns by constants and isolating a pole -/

namespace Power
variable {P : Power S k L} [Fintype T] {b c : T → L}
  {D : T → Submodule S L} {R B : Submodule S L}

theorem change (h : ∀ t, b t ∈ span k (Set.range c)) (hd : ∀ t, D t ≤ R) :
    P.space b D ≤ P.space c (fun _ => R) := by
  apply space_le
  intro t x hx
  have ht := h t
  generalize b t = z at ht ⊢
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact P.term _ _ j (hd _ hx)
  | zero => rw [mul_zero]; exact zero_mem _
  | add z y _ _ hz hy => rw [mul_add]; exact add_mem hz hy
  | smul a z _ hz => rw [mul_smul_comm]; exact smul_mem _ a hz

theorem basic_le (h : ∀ t, b t ∈ span k (Set.range c)) (hb : ∀ t, B ≤ D t) :
    P.space b (fun _ => B) ≤ P.space c D := by
  apply le_trans (change (P := P) (R := B) h (fun _ => le_rfl))
  exact space_le fun t _ hx => P.term _ _ _ (hb t hx)

theorem meet_le (hi : LinearIndependent P.q.fieldRange b)
    (hd : ∀ t, D t ⊓ R ≤ B) :
    P.space b D ⊓ P.space b (fun _ => R) ≤ P.space b (fun _ => B) := by
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  obtain rfl := P.eval_inj hi he
  exact ⟨_,fun t => hd t ⟨hx t,hy t⟩,rfl⟩

end Power

/-- At label i, the coefficient spaces D i may have a pole at i.
All the other coefficient spaces lie in R i. -/
structure PoleData (P : Power S k L) (I T : Type*) [Fintype T] where
  col : I → T → L
  B : Submodule S L
  R : I → Submodule S L
  D : I → T → Submodule S L
  ind : ∀ i, LinearIndependent P.q.fieldRange (col i)
  change : ∀ i j t, col i t ∈ span k (Set.range (col j))
  le : ∀ i t, B ≤ D i t
  regular : ∀ i, B ≤ R i
  away : ∀ i j, i ≠ j → ∀ t, D i t ≤ R j
  meet : ∀ i t, D i t ⊓ R i ≤ B

namespace PoleData
variable {P : Power S k L} [Fintype T] (C : PoleData P I T)

def main (o : I) := P.space (C.col o) (fun _ => C.B)
def extra (i : I) := P.space (C.col i) (C.D i)
def total (o : I) (s : Finset I) := C.main o ⊔ s.sup C.extra

theorem overlap (o i : I) {s : Finset I} (hs : i ∉ s) :
    C.extra i ⊓ C.total o s = C.main o := by
  refine le_antisymm ?_ (le_inf (Power.basic_le (C.change o i) (C.le i)) le_sup_left)
  have h : C.total o s ≤ P.space (C.col i) (fun _ => C.R i) := by
    refine sup_le (Power.change (C.change o i) (fun _ => C.regular i)) (Finset.sup_le ?_)
    exact fun j hj => Power.change (C.change j i) (C.away j i (fun he => hs (he ▸ hj)))
  exact (inf_le_inf_left _ h).trans ((Power.meet_le (C.ind i) (C.meet i)).trans
    (Power.change (C.change i o) (fun _ => le_rfl)))

theorem total_le (o : I) (s : Finset I) {Z : Submodule k L} (h : ∀ i, C.extra i ≤ Z) :
    C.total o s ≤ Z :=
  sup_le ((Power.basic_le (C.change o o) (C.le o)).trans (h o)) (Finset.sup_le (fun i _ => h i))

end PoleData

end

/-!
## Counting the extra sections at a marked point

For a purely inseparable extension of degree d, take a power Q of the
characteristic divisible by every ramification index. Allow an extra pole
of order ⌊ar/Q⌋ in the coefficient corresponding to exponent a. The sum
of the extra dimensions is exactly Q/2 times the contribution d−f.
-/

section
open Finset

theorem sum_quotients {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ∑ a ∈ range (k*r), a/k = k * ∑ j ∈ range r, j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    exact (sum_congr rfl (g := fun _ => r) fun i hi => by
      rw [Nat.mul_add_div hk,Nat.div_eq_of_lt (mem_range.mp hi),add_zero]).trans (by simp)

theorem pole_sum {Q r f d : ℕ} (hr : r ∣ Q) (hq : Q ≠ 0) (hf : r*f=d) :
    2 * ∑ a ∈ range Q, (a*r/Q)*f = Q * (d-f) := by
  obtain ⟨k,hk⟩ := hr
  rw [mul_comm] at hk
  subst Q d
  have h := mul_ne_zero_iff.mp hq
  simp_rw [Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero h.2)]
  rw [← sum_mul, sum_quotients (Nat.pos_of_ne_zero h.1),
    ← show (r-1)*f = r*f-f by rw [Nat.sub_mul, one_mul]]
  calc
    _ = k * ((∑ j ∈ range r, j) * 2) * f := by ring
    _ = _ := by rw [sum_range_id_mul_two]; ring

theorem gain {I : Type*} [Fintype I] (r f : I → ℕ) {d Q : ℕ} (hq : Q ≠ 0)
    (hr : ∀ i, r i ∣ Q) (hf : ∀ i, r i * f i = d) :
    2 * ∑ i, ∑ a ∈ range Q, (a*r i/Q)*f i = Q * ∑ i, (d - f i) := by
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => pole_sum (hr i) hq (hf i)

theorem genus_bound {I : Type*} [Fintype I] (r f : I → ℕ) {d Q N D B b : ℕ}
    (hq : Q ≠ 0) (hb : b ≠ 0) (hr : ∀ i, r i ∣ Q) (hf : ∀ i, r i * f i = d)
    (ν : ℤ) (hB : 2*(B : ℤ) + ν = 2*N*D*d)
    (h : b * (Q*B + ∑ i, ∑ a ∈ range Q, (a*r i/Q)*f i) ≤ b*d * ((N+1)*Q*D)) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + 2*D*d := by
  rw [mul_assoc b d] at h
  have hh := Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hb)
  have h₂ := Nat.mul_le_mul_left 2 hh
  rw [mul_add, gain r f hq hr hf] at h₂
  have h₃ : Q * (2*B + ∑ i, (d-f i)) ≤ Q * (2*d*((N+1)*D)) := by
    convert h₂ using 1 <;> ring
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (Nat.pos_of_ne_zero hq)
  have h₅ : 2*(B : ℤ) + (∑ i, ((d-f i : ℕ) : ℤ)) ≤ 2*d*((N+1)*D) := by exact_mod_cast h₄
  linarith

end

/-! ## Additivity of the gains from distinct marked points -/

open Module Submodule Function
variable {S k L I T : Type*} [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L]

namespace PoleData
variable {P : Power S k L} [Fintype T] (C : PoleData P I T)
  [FiniteDimensional S C.B] [∀ i t, FiniteDimensional S (C.D i t)]
  {Z : Submodule k L} [FiniteDimensional k Z]

omit [∀ i t, FiniteDimensional S (C.D i t)] in
theorem main_dim (o : I) : finrank k (C.main o) = Fintype.card T * finrank S C.B := by
  rw [main,Power.space_dim (C.ind o)]
  simp

omit [FiniteDimensional S C.B] in
theorem extra_dim (g : I → T → ℕ) (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (i : I) : finrank k (C.extra i) = Fintype.card T * finrank S C.B + ∑ t, g i t := by
  rw [extra,Power.space_dim (C.ind i)]
  simp [h,Finset.sum_add_distrib]

theorem total_dim (o : I) (s : Finset I) (g : I → T → ℕ)
    (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (hz : ∀ i, C.extra i ≤ Z) :
    finrank k (C.total o s) = Fintype.card T * finrank S C.B + ∑ i ∈ s, ∑ t, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [total,Finset.sup_empty,sup_bot_eq,C.main_dim,Finset.sum_empty,add_zero]
  | @insert i s hi ih =>
    let _ := Submodule.finiteDimensional_of_le (hz i)
    let _ := Submodule.finiteDimensional_of_le (C.total_le o s hz)
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (C.extra i) (C.total o s)
    have he : C.total o (insert i s) = C.extra i ⊔ C.total o s := by
      rw [total,Finset.sup_insert,total,sup_left_comm]
    rw [C.overlap o i hi, C.main_dim, C.extra_dim g h, ih] at hm
    rw [he,Finset.sum_insert hi]
    omega

theorem total_bound [Fintype I] (o : I) (g : I → T → ℕ)
    (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (hz : ∀ i, C.extra i ≤ Z) :
    Fintype.card T * finrank S C.B + ∑ i, ∑ t, g i t ≤ finrank k Z := by
  rw [← C.total_dim o _ g h hz]
  exact Submodule.finrank_mono (C.total_le o _ hz)

end PoleData

theorem inseparable_bound [Fintype I] [Nonempty I] {P : Power S k L} {Q : ℕ}
    {J : Type*} [Fintype J] [Nonempty J] (C : PoleData P I (J × Fin Q))
    [FiniteDimensional S C.B] [∀ i t, FiniteDimensional S (C.D i t)]
    {d N D : ℕ} (r f : I → ℕ) (hq : Q ≠ 0) (hr : ∀ i, r i ∣ Q)
    (hf : ∀ i, r i * f i = d)
    (ν : ℤ) (hB : 2*(finrank S C.B : ℤ) + ν = 2*N*D*d)
    (hD : ∀ i t, finrank S (C.D i t) = finrank S C.B + (t.2.val*r i/Q)*f i)
    {Z : Submodule k L} [FiniteDimensional k Z]
    (hz : ∀ i, C.extra i ≤ Z) (hZ : finrank k Z ≤ Fintype.card J*d * ((N+1)*Q*D)) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + 2*D*d := by
  have h := (C.total_bound (Classical.arbitrary I) _ hD hz).trans hZ
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← Finset.mul_sum,mul_assoc] at h
  apply genus_bound r f hq (Fintype.card_pos (α := J)).ne' hr hf ν hB
  simpa only [mul_add,mul_assoc,Finset.sum_range] using h

end AWC.Curve
