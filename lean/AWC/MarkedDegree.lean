-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Field degrees of sets of marked functions -/

@[expose] public section
noncomputable section
namespace AWC.Curve

section
open Module IntermediateField Polynomial
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

def layer (K : Type*) [Field K] [Algebra K L] (u : I → L) (s : Finset I) :
    IntermediateField K L := IntermediateField.adjoin K (u '' (s : Set I))

def degree (K : Type*) [Field K] [Algebra K L] (u : I → L) (s : Finset I) :=
  finrank K (layer K u s)

theorem layer_mono {s t : Finset I} (h : s ⊆ t) (u : I → L) :
    layer K u s ≤ layer K u t :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

@[simp] theorem degree_empty (K : Type*) [Field K] [Algebra K L] (u : I → L) :
    degree K u ∅ = 1 := by
  rw [degree,layer,Finset.coe_empty,Set.image_empty,adjoin_empty,IntermediateField.finrank_bot]

theorem degree_insert [DecidableEq I] (K : Type*) [Field K] [Algebra K L] (u : I → L)
    (s : Finset I) (i : I) :
    degree K u (insert i s) = degree K u s * finrank (layer K u s) (layer K u s)⟮u i⟯ := by
  rw [degree,degree,finrank_mul_finrank]
  change finrank K (layer K u (insert i s)) =
    finrank K (IntermediateField.restrictScalars K (layer K u s)⟮u i⟯)
  rw [layer,layer,adjoin_adjoin_left, Finset.coe_insert,Set.image_insert_eq,Set.union_comm,
    Set.singleton_union]

theorem simple_bound {Q : ℕ} (hq : Q ≠ 0) {x : L} (h : ∃ c : K, algebraMap K L c = x^Q) :
    finrank K K⟮x⟯ ≤ Q := by
  obtain ⟨c,hc⟩ := h
  have he : aeval x (X^Q - C c) = 0 := by simp [hc]
  have hi : IsIntegral K x := ⟨_,monic_X_pow_sub_C c hq,he⟩
  rw [adjoin.finrank hi]
  exact (natDegree_le_of_dvd (minpoly.dvd K x he)
    (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hq) c)).trans_eq (natDegree_X_pow_sub_C c)

theorem simple_anti {E F : IntermediateField K L} (h : E ≤ F) (x : L)
    [FiniteDimensional K L] : finrank F F⟮x⟯ ≤ finrank E E⟮x⟯ := by
  let _ := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi := Algebra.IsIntegral.isIntegral (R := E) x
  rw [adjoin.finrank hi,adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  exact (natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower E F x)
    ((minpoly.monic hi).map _).ne_zero).trans (natDegree_map_le)

theorem simple_step (E : IntermediateField K L) {Q : ℕ} (hq : Q ≠ 0) {x : L}
    (h : ∃ c : K, algebraMap K L c = x^Q) : finrank E E⟮x⟯ ≤ Q := by
  obtain ⟨c,hc⟩ := h
  exact simple_bound hq ⟨algebraMap K E c, hc⟩

theorem degree_bound {Q : ℕ} (hq : Q ≠ 0) (u : I → L) (s : Finset I)
    (h : ∀ i, ∃ c : K, algebraMap K L c = u i ^ Q) :
    degree K u s ≤ Q^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [degree_insert,Finset.card_insert_of_notMem hi,pow_succ]
    exact Nat.mul_le_mul ih (simple_step _ hq (h i))

end

/-! ## Truncated powers centred at different marks -/

section
open Module IntermediateField Submodule
variable {k K L S I J T : Type*} [Field k] [Field K] [Field L] [Field S]
  [Algebra k L] [Algebra K L] [Algebra k S] [Algebra S L]
  {Q : ℕ}

def col (Q : ℕ) (b : J → L) (x : L) (t : J × Fin Q) := b t.1 * x ^ (t.2 : ℕ)

def window (k : Type*) [Field k] [Algebra k L] (Q : ℕ) (b : J → L) (x : L) :=
  span k (Set.range (col Q b x))

variable {D : IntermediateField k S} {b : J → L} {x y : L}

theorem constant_mem (hb : ∀ c : D, algebraMap S L c.val ∈ span k (Set.range b))
    {a : ℕ} (ha : a < Q) (c : D) :
    algebraMap S L c.val * x ^ a ∈ window k Q b x := by
  have h := hb c
  generalize algebraMap S L c.val = z at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact subset_span ⟨(i,⟨a,ha⟩),rfl⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add z w _ _ hz hw => rw [add_mul]; exact add_mem hz hw
  | smul r z _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hz

theorem translated_mem (hb : ∀ c : D, algebraMap S L c.val ∈ span k (Set.range b))
    {d : D} (hd : y = x + algebraMap S L d.val) (a r : ℕ) (ha : a+r < Q) (c : D) :
    algebraMap S L c.val * y ^ a * x ^ r ∈ window k Q b x := by
  induction a generalizing r c with
  | zero =>
    rw [pow_zero,mul_one]
    exact constant_mem hb (by omega) c
  | succ a ih =>
    have h₁ := ih (r+1) (by omega) c
    have h₂ := ih r (by omega) (c*d)
    rw [IntermediateField.coe_mul,map_mul] at h₂
    convert add_mem h₁ h₂ using 1
    rw [hd]
    ring

theorem translated_le (hb : ∀ c : D, algebraMap S L c.val ∈ span k (Set.range b))
    (hb' : ∀ t, ∃ c : D, algebraMap S L c.val = b t)
    {d : D} (hd : y = x + algebraMap S L d.val) : window k Q b y ≤ window k Q b x := by
  apply span_le.mpr
  rintro _ ⟨⟨t,a⟩,rfl⟩
  obtain ⟨c,hc⟩ := hb' t
  change col Q b y (t,a) ∈ window k Q b x
  simpa only [col,pow_zero,mul_one,hc] using
    translated_mem hb hd a.val 0 (Q := Q) (by simp) c

theorem enlarge [Algebra k K] [IsScalarTower k K L]
    (h : window k Q b y ≤ window k Q b x) : window K Q b y ≤ window K Q b x :=
  span_le.mpr fun _ hz =>
    span_le_restrictScalars k K _ (h (subset_span hz))

theorem shift_mem (hx : ∃ c : K, algebraMap K L c = x^Q)
    {z : L} (hz : z ∈ window K Q b x) : x * z ∈ window K Q b x := by
  unfold window at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨t,a⟩,rfl⟩ := hz
    change x * (b t * x^a.val) ∈ _
    rw [mul_left_comm,← pow_succ']
    by_cases he : a.val+1 < Q
    · exact subset_span ⟨(t,⟨_,he⟩),rfl⟩
    obtain ⟨c,hc⟩ := hx
    have h : col Q b x (t,⟨0,by omega⟩) ∈ window K Q b x := subset_span (Set.mem_range_self _)
    rw [show a.val+1 = Q by omega, ← hc,mul_comm,← Algebra.smul_def]
    apply Submodule.smul_mem
    simpa [col] using h
  | zero => rw [mul_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
  | smul r z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hz

end

/-!
## Selecting independent marks

Each unsuccessful adjoining step loses at least a factor p. A lower
bound on the joint degree therefore controls how many labels get lost.
-/

open Module IntermediateField Polynomial
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

variable {p s h : ℕ} [hp : Fact p.Prime] [ExpChar K p]
  [FiniteDimensional K L] [IsPurelyInseparable K L]

omit [FiniteDimensional K L] in
theorem short_step (E : IntermediateField K L) (x : L)
    (h : finrank E E⟮x⟯ < p^s) :
    p * finrank E E⟮x⟯ ≤ p^s := by
  let _ := expChar_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨m,hm⟩ := IsPurelyInseparable.finrank_eq_pow E E⟮x⟯ p
  rw [hm,Nat.pow_lt_pow_iff_right hp.out.one_lt] at h
  rw [hm,← pow_succ']
  exact Nat.pow_le_pow_right hp.out.pos h

theorem greedy (u : I → L) (S : Finset I)
    (hu : ∀ i, ∃ c : K, algebraMap K L c = u i ^ (p^s)) :
    ∃ T ⊆ S, degree K u T = (p^s)^T.card ∧
      p^(S.card-T.card) * degree K u S ≤ (p^s)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,hT,ht,hb⟩ := ih
    have hq := (pow_pos hp.out.pos s).ne'
    have he := simple_step (layer K u S) hq (hu i)
    have hc := Finset.card_le_card hT
    by_cases hs : finrank (layer K u S) (layer K u S)⟮u i⟯ = p^s
    · have hf := le_antisymm (simple_step (layer K u T) hq (hu i))
        (hs.ge.trans (simple_anti (layer_mono hT u) (u i)))
      have hn : i ∉ T := fun h => hi (hT h)
      refine ⟨insert i T, Finset.insert_subset_insert i hT,?_,?_⟩
      · rw [degree_insert, ht, hf, Finset.card_insert_of_notMem hn,pow_succ]
      · rw [degree_insert,hs,Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hn,
          Nat.add_sub_add_right,pow_succ (p^s) S.card, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hb
    · have hr := short_step (layer K u S) (u i) (lt_of_le_of_ne he hs)
      refine ⟨T,hT.trans (Finset.subset_insert _ _),ht,?_⟩
      rw [degree_insert,Finset.card_insert_of_notMem hi,
        show S.card+1-T.card = S.card-T.card+1 by omega,
        pow_succ,pow_succ (p^s) S.card]
      exact (le_of_eq (mul_mul_mul_comm _ _ _ _)).trans (Nat.mul_le_mul hb hr)

theorem select (u : I → L) (S : Finset I)
    (hu : ∀ i, ∃ c : K, algebraMap K L c = u i ^ (p^s))
    (hd : (p^s)^S.card ≤ p^h * degree K u S) :
    ∃ T ⊆ S, degree K u T = (p^s)^T.card ∧ S.card-T.card ≤ h := by
  obtain ⟨T,hT,he,hb⟩ := greedy u S hu
  refine ⟨T,hT,he, (Nat.pow_le_pow_iff_right hp.out.one_lt).mp ?_⟩
  exact Nat.le_of_mul_le_mul_right (hb.trans hd) (Module.finrank_pos (R := K) (M := layer K u S))

end AWC.Curve
