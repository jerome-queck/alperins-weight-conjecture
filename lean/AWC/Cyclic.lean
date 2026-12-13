module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Cyclic sums in positive characteristic

Rotation on words proves the Frobenius identity modulo commutators in any
associative algebra, without assuming that the summands commute.
-/

@[expose] public section
noncomputable section
namespace AWC
open MulAction Equiv

section Action
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {X : Type*} [Fintype X]

theorem sum_vanish {P : Type*} [Group P] [MulAction P X] (hP : IsPGroup p P)
    (f : X → k) (hf : ∀ g : P, ∀ x, f (g • x) = f x)
    (hz : ∀ x ∈ fixedPoints P X, f x = 0) : ∑ x, f x = 0 := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient P X)
  let _ (o : orbitRel.Quotient P X) := Fintype.ofFinite (orbit P o.out)
  rw [← (selfEquivSigmaOrbits P X).symm.sum_comp f, Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro o _
  calc
    _ = ∑ _ : orbit P o.out, f o.out := by
      apply Finset.sum_congr rfl
      intro x _
      change f x.val = f o.out
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp x.property
      rw [← hg, hf]
    _ = 0 := by
      obtain ⟨n, hn⟩ := hP.card_orbit o.out
      rw [Nat.card_eq_fintype_card] at hn
      cases n with
      | zero =>
        rw [pow_zero] at hn
        simp [hz _ (mem_fixedPoints_iff_card_orbit_eq_one.mpr hn)]
      | succ m =>
        rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
        simp

theorem perm_sum_fixed (σ : Perm X) {s : ℕ} (hσ : σ ^ p ^ s = 1)
    (f : X → k) (hf : ∀ x, f (σ x) = f x) [DecidableEq X] :
    ∑ x, f x = ∑ x, if σ x = x then f x else 0 := by
  let P := Subgroup.zpowers σ
  have hp : IsPGroup p P :=
    IsPGroup.of_card_dvd_pow ((Nat.card_zpowers σ).symm ▸ orderOf_dvd_iff_pow_eq_one.mpr hσ :
      Nat.card (Subgroup.zpowers σ) ∣ p ^ s)
  let w (x : X) := f x - if σ x = x then f x else 0
  have hw (x : X) : w (σ x) = w x := by simp only [w, hf, σ.injective.eq_iff]
  have hw' (n : ℕ) (x : X) : w ((σ ^ n) x) = w x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, hw, ih]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_vanish hp w ?_ ?_
  · rintro ⟨g, hg⟩ x
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change w ((σ ^ i) x) = _
    cases i with
    | ofNat n => simpa using hw' n x
    | negSucc n =>
      rw [zpow_negSucc]
      simpa using (hw' (n+1) ((σ ^ (n+1))⁻¹ x)).symm
  · intro x hx
    have h : σ x = x := hx (⟨σ, Subgroup.mem_zpowers σ⟩ : P)
    simp [w, h]

end Action

variable {ι : Type*} {A : Type*}
open List.Vector

def wordSplit (ι : Type*) (n : ℕ) : List.Vector ι (n+1) ≃ ι × List.Vector ι n where
  toFun v := (v.head, v.tail)
  invFun w := w.1 ::ᵥ w.2
  left_inv := cons_head_tail
  right_inv w := by simp

def wordEval [Monoid A] (f : ι → A) {n : ℕ} (w : List.Vector ι n) : A :=
  (w.val.map f).prod

theorem sum_words [Semiring A] [Fintype ι] (f : ι → A) (n : ℕ) :
    (∑ i, f i) ^ n = ∑ w : List.Vector ι n, wordEval f w := by
  induction n with
  | zero =>
    let _ : Unique (List.Vector ι 0) :=
      { default := ⟨[], rfl⟩
        uniq := fun v => Subtype.ext (List.length_eq_zero_iff.mp v.2) }
    rw [pow_zero, Fintype.sum_unique]
    rfl
  | succ n ih =>
    rw [pow_succ', ih, Finset.sum_mul, ← (wordSplit ι n).symm.sum_comp (wordEval f),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    rfl

def rot {n : ℕ} (j : ℕ) (v : List.Vector ι n) : List.Vector ι n :=
  ⟨v.val.rotate j, by simp [v.2]⟩

@[simp] theorem rot_zero {n : ℕ} (v : List.Vector ι n) : rot 0 v = v :=
  Subtype.ext v.val.rotate_zero

@[simp] theorem rot_add {n : ℕ} (j k : ℕ) (v : List.Vector ι n) :
    rot k (rot j v) = rot (j+k) v := Subtype.ext (v.val.rotate_rotate j k)

@[simp] theorem rot_full {n : ℕ} (v : List.Vector ι n) : rot n v = v :=
  Subtype.ext ((congrArg (v.val.rotate ·) v.2.symm).trans v.val.rotate_length)

def rotation {n : ℕ} (hn : 0 < n) : Perm (List.Vector ι n) where
  toFun := rot 1
  invFun := rot (n-1)
  left_inv v := by rw [rot_add, add_tsub_cancel_of_le hn, rot_full]
  right_inv v := by rw [rot_add, tsub_add_cancel_of_le hn, rot_full]

theorem rotation_pow {n : ℕ} (hn : 0 < n) : (rotation hn : Perm (List.Vector ι n)) ^ n = 1 := by
  have h (m : ℕ) (v : List.Vector ι n) : (rotation hn ^ m) v = rot m v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih]; exact rot_add m 1 _
  ext v : 1
  rw [h, rot_full, Perm.one_apply]

theorem cyclic_mul_pow [Monoid A] {B : Type*} {f : A → B}
    (hf : ∀ a b, f (a*b) = f (b*a)) (a b : A) (n : ℕ) :
    f ((a*b)^n) = f ((b*a)^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, hf, ← mul_assoc, ← pow_succ']

theorem cyclic_pow_sum {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [Semiring A] [Fintype ι] (f : A →+ k) (hf : ∀ a b, f (a*b) = f (b*a))
    (x : ι → A) (s : ℕ) :
    f ((∑ i, x i) ^ (p^s)) = ∑ i, f (x i ^ (p^s)) := by
  classical
  have hn := pow_pos hp.out.pos s
  let σ : Perm (List.Vector ι (p^s)) := rotation hn
  let w (v : List.Vector ι (p^s)) := f (wordEval x v)
  have hrot (v : List.Vector ι (p^s)) : w (σ v) = w v := by
    change f (((v.val.rotate 1).map x).prod) = f ((v.val.map x).prod)
    cases v.val with
    | nil => simp
    | cons a l => simp [List.rotate_cons_succ, hf (x a)]
  rw [sum_words, map_sum, perm_sum_fixed σ (rotation_pow hn) w hrot]
  symm
  refine Fintype.sum_of_injective (List.Vector.replicate (p^s)) ?_ _ _ ?_ ?_
  · intro i j hij
    have h := congrArg Subtype.val hij
    change List.replicate (p^s) i = List.replicate (p^s) j at h
    cases he : p^s with
    | zero => omega
    | succ n => simp [he, List.replicate_succ] at h; exact h.1
  · intro v hv
    have hne : Nonempty ι := ⟨v.get ⟨0,hn⟩⟩
    refine ite_eq_right fun he => hv ?_
    obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp
      (show v.val.rotate 1 = v.val from congrArg Subtype.val he)
    rw [v.2] at ha
    exact ⟨a, Subtype.ext ha.symm⟩
  · intro i
    have h : σ (List.Vector.replicate (p^s) i) = List.Vector.replicate (p^s) i :=
      Subtype.ext (List.rotate_replicate _ _ _)
    rw [ite_eq_left h]
    change _ = f (((List.replicate (p^s) i).map x).prod)
    rw [List.map_replicate, List.prod_replicate]

def cyclicPower {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [Semiring A] (f : A →+ k) (hf : ∀ a b, f (a*b) = f (b*a)) (s : ℕ) : A →+ k where
  toFun x := f (x ^ (p^s))
  map_zero' := by rw [zero_pow (pow_pos (Fact.out : p.Prime).pos s).ne', map_zero]
  map_add' x y := by
    simpa using cyclic_pow_sum (p := p) f hf (fun i : Bool => cond i x y) s

end AWC
