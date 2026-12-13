module

public import AWC.MarkedDegree
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Truncated powers centred at different marks -/

@[expose] public section
noncomputable section
namespace AWC.Curve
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

end AWC.Curve
